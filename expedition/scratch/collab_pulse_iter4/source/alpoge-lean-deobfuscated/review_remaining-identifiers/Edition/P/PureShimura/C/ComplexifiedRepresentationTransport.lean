/- Reading edition
Transports Lie algebra representations and pullback subspaces along field embeddings into
ℂ, showing bracket compatibility, commutator identities and adjoin memberships extend from
rational generators to their complex spans.
-/

import P.PureShimura.L.LieBracketCompatibilityDecompositions
import P.PureShimura.P.PadicReductionsAndInvariance
import P.PureShimura.B.BoundedDenominatorTracesInSemisimpleBlocks
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.BoundedRepresentation
open Matrix Complex PureShimura2.L PureShimura2.HasPermutationExpansion W
open Siegel2 (MatrixFamily toR hcLe2)
open AdicBranch (IsIntegralAutomorph)
open Lie (monoElt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g : ℕ} {L : LieLattice2 n} {ι κ K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
theorem map_mem_adjoin (f : K →+* K') {s : Set (Matrix ι ι K)} {B : Subalgebra K' (Matrix ι ι K')} (h : ∀ a ∈ s, a.map f ∈ B) {x}
    (m : x ∈ Algebra.adjoin K s) : x.map f ∈ B := by
  change f.mapMatrix x ∈ B
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact Set.mem_of_eq_of_mem (Matrix.diagonal_map (map_zero f)) (B.algebraMap_mem (f r))
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
omit [Fintype ι] [DecidableEq ι] in
theorem map_guardedPhi [CharZero K] [CharZero K'] (f : K →+* K') (ρ : Vec2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) (x : Vec2 n K) :
    (guardedPhi ρ K x).map f = guardedPhi ρ K' (f ∘ x) := by
  ext i j; simp [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem comp_smul6 (f : K →+* K') (c : K) (x : κ → K) : f ∘ (c • x) = f c • (f ∘ x) := funext fun _ => map_mul f _ _
def submoduleComap2 (f : K →+* K') (W : Submodule K' (κ → K')) : Submodule K (κ → K) where
  carrier := {x | f ∘ x ∈ W}
  add_mem' {a b} p q := show f ∘ (a + b) ∈ W from (funext fun _ => map_add f _ _ : f ∘ (a + b) = f ∘ a + f ∘ b) ▸ add_mem p q
  zero_mem' := Set.mem_of_eq_of_mem (x := f ∘ (0 : κ → K)) (funext fun _ => map_zero f) W.zero_mem
  smul_mem' c x p := show f ∘ (c • x) ∈ W from comp_smul6 f c x ▸ W.smul_mem _ p
theorem mem_pullback_of_comp_eq {f : K →+* K'} {W : Submodule K' (κ → K')} {x z} (e : f ∘ x = z) (m : z ∈ W) : x ∈ submoduleComap2 f W := show f ∘ x ∈ W from e ▸ m
theorem ringHom_comp_cast_eq [CharZero K] (f : K →+* ℂ) (x : Vec2 n ℚ) : (f ∘ fun i => (x i : K)) = permutationTags (countable_algebraicClosure_rat x) :=
  funext fun _ => (map_ratCast f _).trans (ofReal_ratCast _).symm
theorem cast_mem_degreeBlock {U : RationalSubspace n} {x} (m : x ∈ U) : permutationTags (countable_algebraicClosure_rat x) ∈ degreeBlock U := Submodule.subset_span ⟨x, m, rfl⟩
theorem degreeBlock_mono4 {U V : RationalSubspace n} (h : U ≤ V) : degreeBlock U ≤ degreeBlock V := span_le_of_real_mem fun _ m => cast_mem_degreeBlock (h m)
theorem bilinear_vanishes_on_degreeBlock {M : Type} [AddCommGroup M] [Module ℂ M] {U V : RationalSubspace n} (B : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ U, ∀ z ∈ V, B (permutationTags (countable_algebraicClosure_rat x)) (permutationTags (countable_algebraicClosure_rat z)) = 0) : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock V, B x z = 0 := fun x a _ b =>
  span_le_of_real_mem (W := LinearMap.ker (B x)) (fun z b => span_le_of_real_mem (W := LinearMap.ker (B.flip _)) (fun x a => h x a z b) a) b
variable (L) in
def adMulVecBilin : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ := mulVecBilin ℂ ℂ ∘ₗ adLinear L ℂ
theorem ad_cast_mulVec (x z : Vec2 n ℚ) : ad L ℂ (permutationTags (countable_algebraicClosure_rat x)) *ᵥ permutationTags (countable_algebraicClosure_rat z) = permutationTags (countable_algebraicClosure_rat (ad L ℚ x *ᵥ z)) := by rw [← ad_cast_mulVec_cast, complexify_ad, monoElt]
theorem span_normalizes_of_le_centralizer {U V : RationalSubspace n} (h : ∀ x ∈ U, ∀ z ∈ V, ad L ℚ z *ᵥ x = 0) : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock V, ad L ℂ x *ᵥ z = 0 :=
  bilinear_vanishes_on_degreeBlock (adMulVecBilin L) fun x a z b => (ad_cast_mulVec x z).trans (by rw [ad_mul_vec_antisymm, h x a z b, neg_zero, complexify_ratCast2]; exact funext fun _ => Rat.cast_zero)
theorem semisimple_of_nondegenerate {V : Condition n ℂ} (h : IsNondegenerateSubalgebra L V) : IsSemisimpleSubalgebra L V := ⟨h.1, fun I l s a => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  a x m _ (ad_mul_vec_antisymm (L := L) x y ▸ neg_mem (s y p x m))⟩

variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : Siegel2.CoordinateFamily g} {i : MatrixFamily g ℚ}
theorem complexified_bracket_compat (h : ∀ x ∈ U, ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock U,
    guardedPhi ρ ℂ (ad D.L ℂ x *ᵥ z) = guardedPhi ρ ℂ x * guardedPhi ρ ℂ z - guardedPhi ρ ℂ z * guardedPhi ρ ℂ x := fun x a z b => sub_eq_zero.1
  (bilinear_vanishes_on_degreeBlock ((adMulVecBilin D.L).compr₂ (guardedPhi ρ ℂ) - LinearMap.compl₁₂ (LinearMap.mul ℂ (MatrixFamily g ℂ) - (LinearMap.mul ℂ _).flip) (guardedPhi ρ ℂ) (guardedPhi ρ ℂ)) (fun x a z b =>
    sub_eq_zero.2 (by
      change guardedPhi ρ ℂ (ad D.L ℂ _ *ᵥ _) = guardedPhi ρ ℂ _ * guardedPhi ρ ℂ _ - guardedPhi ρ ℂ _ * guardedPhi ρ ℂ _
      rw [ad_cast_mulVec]; simp only [complexify_ratCast2, linearExtension_ratCast, h x a z b]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) x a z b)
theorem commutator_ext_to_complex [CharZero K] (f : K →+* ℂ) {Λ : MatrixFamily g K} {w : Vec2 D.n K} (h : ∀ x ∈ U, Λ * guardedPhi ρ K (fun i => x i) -
    guardedPhi ρ K (fun i => x i) * Λ = guardedPhi ρ K (ad D.L K w *ᵥ fun i => x i)) : ∀ x ∈ degreeBlock U,
      Λ.map f * guardedPhi ρ ℂ x - guardedPhi ρ ℂ x * Λ.map f = guardedPhi ρ ℂ (ad D.L ℂ (f ∘ w) *ᵥ x) :=
  span_le_of_real_mem (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ guardedPhi ρ ℂ) (guardedPhi ρ ℂ ∘ₗ adMulVecBilin D.L (f ∘ w))) fun x m => by
    have := congrArg f.mapMatrix (h x m)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, map_guardedPhi, map_ad_mulVec, ringHom_comp_cast_eq] at this
    exact this
theorem dual_comp_map_mulVec (φ : ℂ →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (x : Vec2 n ℂ) : φ ∘ (A.map (Rat.castHom ℂ) *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
theorem eq_zero_of_trace_orthogonal4 (h : y ∈ D.X) (t : ∀ b ∈ project2 U, ad D.L ℝ y *ᵥ b ∈ project2 U) (x : Vec2 D.n ℂ) (p : ∀ b ∈ degreeBlock U, ad D.L ℂ b *ᵥ x = 0)
    (q : ∀ z, (∀ b ∈ degreeBlock U, ad D.L ℂ b *ᵥ z = 0) → (ad D.L ℂ x * ad D.L ℂ z).trace = 0) : x = 0 := by
  have k : ∀ z ∈ project2 (D.lieCenter U), ad D.L ℝ y *ᵥ z ∈ project2 (D.lieCenter U) := fun z m => mem_realSpan_centralizer_iff.2 fun b o => by
    rw [base_scale_input, mem_realSpan_centralizer_iff.1 m b o, mem_realSpan_centralizer_iff.1 m _ (ad_mul_vec_antisymm (L := D.L) b y ▸ neg_mem (t b o)), mulVec_zero, add_zero]
  refine funext fun j => (Module.Basis.ofVectorSpace ℚ ℂ).ext_elem fun o => ?_
  change (Module.Basis.ofVectorSpace ℚ ℂ).coord o _ = (Module.Basis.ofVectorSpace ℚ ℂ).coord o 0
  generalize (Module.Basis.ofVectorSpace ℚ ℂ).coord o = φ
  have m : countable_algebraicClosure_rat (φ ∘ x) ∈ project2 (D.lieCenter U) := cast_mem_realSpan (mem_centralizer_iff2.2 fun b o => by
    rw [← dual_comp_map_mulVec, ad_map_ringHom, show Rat.castHom ℂ ∘ b = permutationTags (countable_algebraicClosure_rat b) from (complexify_ratCast2 b).symm, p _ (cast_mem_degreeBlock o)]; exact funext fun _ => map_zero φ)
  refine (Rat.cast_eq_zero (α := ℝ).1 (congrFun (by_contra fun n => (killing_twist_neg_definite h n).ne ?_ : countable_algebraicClosure_rat (φ ∘ x) = 0) j)).trans (map_zero φ).symm
  refine (realSpan_le_iff (W := LinearMap.ker (dotProductBilin ℝ ℝ (countable_algebraicClosure_rat (φ ∘ x)) ∘ₗ (killingMatrix2 D.L ℝ).mulVecLin))).2 (fun w o => ?_)
    (involution_mulVec_eq (y := y) _ ▸ add_mem m (Submodule.smul_mem _ _ (k _ (k _ m))))
  have := congrArg (fun c => (φ c : ℝ)) ((killing_eq_trace_ad_mul _ _).trans (q _ fun b u => (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2
    (span_normalizes_of_le_centralizer (fun x a z b => mem_centralizer_iff2.1 a z b) _ (cast_mem_degreeBlock o) b u))))
  change countable_algebraicClosure_rat (φ ∘ x) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat w = 0
  rw [show killingMatrix2 D.L ℂ *ᵥ permutationTags (countable_algebraicClosure_rat w) = fun i => ((killingMatrix2 D.L ℚ *ᵥ w) i : ℂ) by ext; simp [killingMatrix2, mulVec, dotProduct, permutationTags, countable_algebraicClosure_rat]] at this
  rw [show killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat w = fun i => ((killingMatrix2 D.L ℚ *ᵥ w) i : ℝ) by ext; simp [killingMatrix2, mulVec, dotProduct, countable_algebraicClosure_rat]]
  rw [dotProduct_comm] at this ⊢
  simp only [dotProduct, ← Rat.smul_def, map_sum, map_smul, map_zero] at this
  simpa [dotProduct, countable_algebraicClosure_rat] using this
theorem residue_commutes_complexified (h : UniformResiduesBelowDepth y U ρ τ i) : ∀ x ∈ degreeBlock U, i.map Rat.cast * guardedPhi ρ ℂ x = guardedPhi ρ ℂ x * i.map Rat.cast := fun x m => sub_eq_zero.1
  ((commutator_ext_to_complex (Rat.castHom ℂ) (w := 0) (fun x m => by
    rw [ad_zero, zero_mulVec, map_zero, linearExtension_ratCast]; exact sub_eq_zero.2 (h.im.2.2 x m)) x m).trans (by
      rw [show Rat.castHom ℂ ∘ (0 : Vec2 D.n ℚ) = 0 from funext fun _ => map_zero _, ad_zero, zero_mulVec, map_zero]))
theorem mem_adjoin_of_rep_mem_adjoin (h : UniformResiduesBelowDepth y U ρ τ i) {m : ℕ} {σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ} (s : SpecialSet2 y U σ) {S : Set (Vec2 D.n ℂ)} (l : S ⊆ degreeBlock U) {x}
    (a : x ∈ degreeBlock U) (b : guardedPhi ρ ℂ x ∈ Algebra.adjoin ℂ (guardedPhi ρ ℂ '' S ∪ {i.map Rat.cast})) : σ x ∈ Algebra.adjoin ℂ (σ '' S) := by
  have u := h.un m σ s 1
  rw [one_smul] at u
  set F := FreeAlgebra.lift ℂ fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)
  set F' := FreeAlgebra.lift ℂ fun x : U => σ (permutationTags (countable_algebraicClosure_rat x))
  set j := i.map (Rat.cast : ℚ → ℂ)
  have k : ∀ x ∈ degreeBlock U, ∃ p, F p = guardedPhi ρ ℂ x ∧ F' p = σ x := fun x a => (span_le_of_real_mem (W := (LinearMap.range (F.toLinearMap.prod
    F'.toLinearMap)).comap ((guardedPhi ρ ℂ).prod σ)) (fun x m => ⟨FreeAlgebra.ι ℂ ⟨x, m⟩, Prod.ext ((FreeAlgebra.lift_ι_apply _ _).trans
      ((congrArg _ (complexify_ratCast2 x)).trans (linearExtension_ratCast ρ ℂ x)).symm) (FreeAlgebra.lift_ι_apply _ _)⟩) a).imp fun _ => Prod.ext_iff.1
  have c : ∀ p, Commute (1 + I • j) (F p) := fun p => (Commute.one_left _).add_left (Commute.smul_left (by
    induction p with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← linearExtension_ratCast, ← complexify_ratCast2]; exact residue_commutes_complexified h _ (cast_mem_degreeBlock x.2)
    | mul a b p q => rw [map_mul]; exact p.mul_right q
    | add a b p q => rw [map_add]; exact p.add_right q) I)
  have hJSq : j * j = -1 := (map_mul (Rat.castHom ℂ).mapMatrix i i).symm.trans (by rw [h.im.1, map_neg, map_one])
  have z : ∀ b ∈ Algebra.adjoin ℂ (guardedPhi ρ ℂ '' S ∪ {j}), ∃ p, (1 + I • j) * b = (1 + I • j) * F p ∧ F' p ∈ Algebra.adjoin ℂ (σ '' S) :=
    fun b m => by
      induction m using Algebra.adjoin_induction with
      | mem x m =>
        obtain ⟨x, m, rfl⟩ | rfl := m
        · exact (k x (l m)).imp fun p e => ⟨by rw [e.1], Algebra.subset_adjoin ⟨x, m, by rw [e.2]⟩⟩
        · refine ⟨-I • 1, ?_, by rw [map_smul, map_one]; exact Subalgebra.smul_mem _ (one_mem _) _⟩
          rw [map_smul, map_one, mul_smul_comm, mul_one, add_mul, one_mul, smul_mul_assoc, hJSq, smul_add, smul_smul, neg_mul, I_mul_I]; module
      | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes], by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p + q, by rw [map_add, mul_add, mul_add, a, a'], map_add F' p q ▸ add_mem b b'⟩
      | mul x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p * q, by rw [map_mul, ← mul_assoc, a, (c p).eq, mul_assoc, a', ← mul_assoc, ← (c p).eq, mul_assoc],
          map_mul F' p q ▸ mul_mem b b'⟩
  obtain ⟨p, e, o⟩ := z _ b
  obtain ⟨q, e1, e2⟩ := k x a
  rwa [← e2, sub_eq_zero.1 ((map_sub F' q p).symm.trans (u _ (by rw [map_sub, mul_sub, e1, e, sub_self])))]
theorem mem_eigenspace_iff3 (h : y ∈ D.X) {x : Vec2 D.n ℂ} : D.bracket2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔
    ad D.L ℂ (I • permutationTags y) *ᵥ x = x ∨ ad D.L ℂ (I • permutationTags y) *ᵥ x = -x := by
  have c := tripotent_of_mem_period (mem_periodPoints2 h)
  rw [upperProj_eq, pm_eq_lowerProj, ad_smul, ← iSmulAd, or_comm]
  refine ⟨Or.imp (fun e => by conv_lhs => rw [← e, mulVec_mulVec, mul_posProj c, e]) (Upper.wt c), Or.imp (fun e => ?_) fun e => ?_⟩
  · rw [posProj, smul_mulVec, add_mulVec, ← mulVec_mulVec, e, e]; module
  · rw [negProj, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
def restrictLieHom2 {V : Condition n ℂ} (s : Lie.Sub L V) (σ : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ x ∈ V, ∀ z ∈ V, σ (ad L ℂ x *ᵥ z) = σ x * σ z - σ z * σ x) : hbStep s →ₗ⁅ℂ⁆ Matrix ι ι ℂ :=
  ⟨σ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem ad_commute_rational {ω} (o : ω ∈ PureShimura2.W.boundedIntegralGeneratorData D) (z v : Vec2 D.n ℂ) :
    ad D.L ℂ z *ᵥ ω.map (Rat.castHom ℂ) *ᵥ v = ω.map (Rat.castHom ℂ) *ᵥ ad D.L ℂ z *ᵥ v := by
  refine (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)
  refine span_le_of_real_mem (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulRight ℂ _ ∘ₗ adLinear D.L ℂ) (LinearMap.mulLeft ℂ _ ∘ₗ adLinear D.L ℂ))
    (fun q _ => ?_) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
  change ad D.L ℂ _ * _ = _ * ad D.L ℂ _
  rw [← ringHom_comp_cast_eq (Rat.castHom ℂ), ← ad_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [o]
theorem hyPolar (t : IsIntegralAutomorph) (x : Vec2 n ℂ) : t ∘ t.symm ∘ x = x := funext fun _ => t.apply_symm_apply _
theorem ResidueVector (hy : y ∈ D.X) (t : IsIntegralAutomorph) (z : Vec2 D.n ℂ) : monoElt D.L ℂ (t ∘ (I • permutationTags y)) (monoElt D.L ℂ (t ∘ (I • permutationTags y))
    (monoElt D.L ℂ (t ∘ (I • permutationTags y)) z)) = monoElt D.L ℂ (t ∘ (I • permutationTags y)) z := by
  have := congrArg (fun A => t ∘ (A *ᵥ (t.symm ∘ z))) (tripotent_of_mem_period (mem_periodPoints2 hy))
  simp only [iSmulAd, ← ad_smul, ← mulVec_mulVec] at this
  change t ∘ monoElt _ _ _ (monoElt _ _ _ (monoElt _ _ _ _)) = t ∘ monoElt _ _ _ _ at this
  simpa only [galois_bracket, hyPolar] using this
theorem decomposition_invariant {Z E H V W : Condition D.n ℂ} (hStage8 : IsNondegenerateSubalgebra D.L V) (s : HasLocalProductExpansion (𝔤 := G D.L ℂ) Z E H (hbStep hStage8.1)) (hBlockEq6 : degreeBlock U = Z ⊔ (E ⊔ V)) (t : IsIntegralAutomorph)
    {l : List (SquareMatrix D.n ℂ)} (l1 : ∀ A ∈ l, ∃ Z ∈ degreeBlock U, ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z)
    (routing_lower_bound : ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * iSmulAd D.L (permutationTags y) * l.prod⁻¹) *ᵥ w) ∈ W) : ∃ α α' : Module.End ℂ (G D.L ℂ),
    neatCompatibleMonoid (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : Condition D.n ℂ) (hbStep hStage8.1) α ∧
    neatCompatibleMonoid (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : Condition D.n ℂ) (hbStep hStage8.1) α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ W, monoElt D.L ℂ (α (t ∘ (I • permutationTags y))) w ∈ W := by
  have := hStage8.killingMatrix2
  let ψ : SquareMatrix D.n ℂ →* Module.End ℂ (G D.L ℂ) := (Matrix.toLinAlgEquiv' (R := ℂ)).toMonoidHom.comp (t : ℂ →+* ℂ).mapMatrix.toMonoidHom
  have k : ∀ x ∈ degreeBlock U, ad D.L ℂ x ^ 3 = 0 →
      neatCompatibleMonoid (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : Condition D.n ℂ) (hbStep hStage8.1) (ψ (quadraticExp (ad D.L ℂ x))) := fun Z p q => by
    have q' : ad D.L ℂ (t ∘ Z) ^ 3 = 0 := (congrArg (· ^ 3) (ad_map_ringHom (t : ℂ →+* ℂ) Z)).symm.trans
      ((map_pow (t : ℂ →+* ℂ).mapMatrix _ 3).symm.trans (by rw [q, map_zero]))
    have e : ∀ z, ψ (quadraticExp (ad D.L ℂ Z)) z = quadraticExp (ad D.L ℂ (t ∘ Z)) *ᵥ z := fun z => congrArg (· *ᵥ z)
      (show (t : ℂ →+* ℂ).mapMatrix _ = _ by
        rw [quadraticExp, quadraticExp, map_add, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_pow, ad_map_ringHom, map_inv₀, map_ofNat]; rfl)
    refine s.inner_frame_apply_eq_matrix_sum (hBlockEq6.le (galois_mem_complexBlock t p)) (fun z : Vec2 D.n ℂ => ?_) (fun z : Vec2 D.n ℂ => (e z).trans ?_) fun u v => ?_
    · have := congrArg (· *ᵥ z) q'
      simp only [pow_three, ← mulVec_mulVec, zero_mulVec] at this
      exact this
    · rw [quadraticExp, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
    · rw [e, e, e]; exact (isAut_exp_of_ad_cube_zero q').monoElt u v
  obtain ⟨g', e, o, hOneLeITwo, hAlphaLe⟩ := List.prod_induction (fun A => ∃ A', A * A' = 1 ∧ harm D.L A ∧
    neatCompatibleMonoid (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : Condition D.n ℂ) (hbStep hStage8.1) (ψ A) ∧
    neatCompatibleMonoid (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : Condition D.n ℂ) (hbStep hStage8.1) (ψ A'))
    (fun A B ⟨A', e, o, p, q⟩ ⟨B', e', o', p', q'⟩ => ⟨B' * A', by rw [mul_assoc, ← mul_assoc B, e', one_mul, e], o.mul o',
      map_mul ψ A B ▸ p.mul s.modularAction p', map_mul ψ B' A' ▸ q'.mul s.modularAction q⟩)
    ⟨1, mul_one _, fun x => by simp, map_one ψ ▸ neatCompatibleMonoid.one2, map_one ψ ▸ neatCompatibleMonoid.one2⟩ fun A u => by
      obtain ⟨Z, p, q, rfl⟩ := l1 A u
      exact ⟨_, truncExp_mul_truncExp_neg q, isAut_exp_of_ad_cube_zero q, k Z p q, ad_neg (L := D.L) Z ▸ k _ (neg_mem p) (by rw [ad_neg, neg_pow, q, mul_zero])⟩
  refine ⟨_, _, hOneLeITwo, hAlphaLe, by rw [← map_mul, e, map_one], by rw [← map_mul, mul_eq_one_comm.1 e, map_one], fun z p => ?_⟩
  have := routing_lower_bound _ ((hyPolar t z).symm ▸ p)
  rw [inv_eq_right_inv e, iSmulAd, ← ad_smul, ← o.ad_mulVec_eq_conj e, ← monoElt, galois_bracket, hyPolar] at this
  exact Set.mem_of_eq_of_mem (congrArg (monoElt D.L ℂ · z) (comp_mulVec_map (t : ℂ →+* ℂ) _ _).symm) this
set_option maxHeartbeats 800000 in
theorem exists_pow_eval_lower_bound (fx : UniformConjugationBound) (hAtZero3 : ∀ c : ℂ, (∀ σ : IsIntegralAutomorph, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {𝔢 : RationalSubspace D.n} (d : isAdmissible y U 𝔢)
    (m : D.partner y = traceOrthogonalCenter y ⊔ D.shiftDerivation (D.partner y)) (ke : IsSemisimpleSubalgebra D.L (degreeBlock 𝔢)) (isUnit_killingMatrix_det : IsSemisimpleSubalgebra D.L (degreeBlock U)) (h : UniformResiduesBelowDepth y U ρ τ i) {H : Condition D.n ℂ}
    (h1 : Lie.Sub D.L H) (h2 : H ≤ degreeBlock (D.partner y))
    (rk : ∀ x ∈ 𝔢, permutationTags (countable_algebraicClosure_rat x) ∈ Submodule.span ℂ {b | ∃ ω ∈ PureShimura2.W.boundedIntegralGeneratorData D, ∃ a ∈ H, b = ω.map (Rat.castHom ℂ) *ᵥ a})
    (ht : ∀ W ≤ degreeBlock (D.shiftDerivation (D.partner y)), (∀ a ∈ H, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : IsIntegralAutomorph, ∃ l : List (SquareMatrix D.n ℂ),
      (∀ A ∈ l, ∃ Z ∈ degreeBlock (D.partner y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * iSmulAd D.L (permutationTags y) * l.prod⁻¹) *ᵥ w) ∈ W)
    (ar : ∀ (N : Submodule ℂ (MatrixFamily g ℂ)) (B : Subalgebra ℂ (MatrixFamily g ℂ)), 1 ∈ N → (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) →
      (∀ t : IsIntegralAutomorph, ∀ a ∈ N, a.map t ∈ N) → (hcLe2 τ).map ofReal ∈ N → (∀ Λ ∈ N, ∀ x ∈ H,
        (∀ z ∈ degreeBlock U, Λ * guardedPhi ρ ℂ z - guardedPhi ρ ℂ z * Λ = guardedPhi ρ ℂ (ad D.L ℂ x *ᵥ z)) → Λ ∈ B) → ∀ x ∈ degreeBlock U, guardedPhi ρ ℂ x ∈ B) :
    ∀ 𝔰, 𝔰 = degreeBlock (D.shiftDerivation (D.partner y)) ⊓ (H ⊔ degreeBlock (traceOrthogonalCenter y)) → IsSemisimpleSubalgebra D.L 𝔰 ∧ 𝔰 ≤ H ∧
      (∀ a, Intertwining2 D.L a (degreeBlock (traceOrthogonalCenter y) ⊔ degreeBlock 𝔢 ⊔ 𝔰) → Intertwining2 D.L a (degreeBlock U)) ∧ ∀ m (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ), SpecialSet2 y U σ →
        ∀ x ∈ degreeBlock U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(degreeBlock U ⊓ (𝔰 ⊔ degreeBlock 𝔢))) := by
  have hy := d.2.1.1.1
  have hULe : U ≤ D.partner y := (le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)
  have zc : ∀ x ∈ traceOrthogonalCenter y, ∀ z ∈ D.partner y, ad D.L ℚ z *ᵥ x = 0 := fun x u => mem_centralizer_iff2.1 u.2
  have hBlockEq6 : degreeBlock (D.partner y) = degreeBlock (traceOrthogonalCenter y) ⊔ (degreeBlock 𝔢 ⊔ degreeBlock U) := by rw [← Ab.degreeBlock_sup, ← Ab.degreeBlock_sup, d.2.2.1, ← m]
  obtain ⟨w, hwMem, a₀, a1, e0⟩ := Submodule.mem_sup.1 (show y ∈ project2 (traceOrthogonalCenter y ⊔ 𝔢) ⊔ project2 U by
    rw [← realSpan_sup, sup_assoc, d.2.2.1, ← m]; exact (admissible_minimal_subspace hy).2.2)
  rw [← d.2.2.1, Ab.degreeBlock_sup] at ht ⊢
  rintro _ rfl
  have hStage8 := nondegenerate_of_semisimple isUnit_killingMatrix_det
  have := hStage8.killingMatrix2
  have s : HasLocalProductExpansion (𝔤 := G D.L ℂ) (degreeBlock (traceOrthogonalCenter y)) (degreeBlock 𝔢) H (hbStep hStage8.1) := ⟨fun a p b q => span_normalizes_of_le_centralizer zc a p b (hBlockEq6.ge q),
    span_normalizes_of_le_centralizer fun x u z v => mem_centralizer_iff2.1 (d.2.2.2.1 u) z v, nondegenerate_of_semisimple ke, h1, h2.trans hBlockEq6.le⟩
  have hom := complexified_bracket_compat fun x a => (h.re.2.2.2.1 x a).2
  have inj := Ab.rep_injOn_complexSpan h.re.2.2.1
  have a2 : ∀ (t : IsIntegralAutomorph) (r : ℂ), t ∘ (r • permutationTags a₀) ∈ degreeBlock U := fun t r => galois_mem_complexBlock t (Submodule.smul_mem _ r (complexify_mem_iff_mem_real.2 a1))
  have hDecomp : ∀ (t : IsIntegralAutomorph) (r : ℂ), t ∘ (r • permutationTags w) ∈ degreeBlock (traceOrthogonalCenter y) ⊔ degreeBlock 𝔢 ∧ t ∘ (r • permutationTags y) = t ∘ (r • permutationTags w) + t ∘ (r • permutationTags a₀) := fun t r =>
    ⟨Ab.degreeBlock_sup.le (galois_mem_complexBlock t (Submodule.smul_mem _ r (complexify_mem_iff_mem_real.2 hwMem))), funext fun j => by simp [← congrFun e0 j, permutationTags, mul_add]⟩
  have key : ∀ (t : IsIntegralAutomorph) (r : ℂ), ∀ x ∈ degreeBlock U, ad D.L ℂ (t ∘ (r • permutationTags y)) *ᵥ x = ad D.L ℂ (t ∘ (r • permutationTags a₀)) *ᵥ x := fun t r x p =>
    (congrArg (ad D.L ℂ · *ᵥ x) (hDecomp t r).2).trans (s.augmentedCoords.eq (hDecomp t r).1 p _)
  have sc : ∀ (t : IsIntegralAutomorph) (r : ℂ), t ∘ (r • permutationTags a₀) = t (r * -I) • t ∘ (I • permutationTags a₀) := fun t r => funext fun j =>
    (congrArg t (show r * _ = r * -I * (I * _) by linear_combination r * permutationTags a₀ j * I_mul_I)).trans (map_mul t _ _)
  let a : IsIntegralAutomorph → hbStep hStage8.1 := fun t => ⟨_, a2 t I⟩
  have hFixedIff : ∀ t : IsIntegralAutomorph, ∀ x (p : x ∈ degreeBlock U), D.bracket2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔ ⁅a t, (⟨_, galois_mem_complexBlock t p⟩ : hbStep hStage8.1)⁆ = ⟨_, galois_mem_complexBlock t p⟩ ∨
      ⁅a t, (⟨_, galois_mem_complexBlock t p⟩ : hbStep hStage8.1)⁆ = -⟨_, galois_mem_complexBlock t p⟩ := fun t x p => by
    have e := (galois_bracket t _ _).trans (key t I _ (galois_mem_complexBlock t p))
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (mem_eigenspace_iff3 hy).trans (or_congr (t.injective.comp_left.eq_iff.symm.trans e.congr_left)
      (t.injective.comp_left.eq_iff.symm.trans (Eq.congr e (funext fun _ => map_neg t _))))
  have sp : ∀ m (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ) (p : SpecialSet2 y U σ), IteratedContraction (Set.range a) (restrictLieHom2 hStage8.1 σ fun x u => (p x u).1) :=
    fun m σ p => Set.forall_mem_range.2 fun t x e => by
      obtain ⟨x, u, rfl⟩ : ∃ x', ∃ u : x' ∈ degreeBlock U, x = ⟨_, galois_mem_complexBlock t u⟩ := ⟨_, galois_mem_complexBlock t.symm x.2, Subtype.ext (hyPolar t _).symm⟩
      exact (p x u).2 ((hFixedIff t x u).2 e) t
  let c : IsIntegralAutomorph → MatrixFamily g ℂ := fun t => (hcLe2 τ).map ((t : ℂ →+* ℂ).comp ofRealHom) - guardedPhi ρ ℂ (t ∘ ((2 : ℂ) • permutationTags a₀))
  have c1 : ∀ t : IsIntegralAutomorph, c t ∈ Algebra.adjoin ℂ {guardedPhi ρ ℂ (t ∘ (I • permutationTags a₀)), i.map Rat.cast} := fun t => by
    have k : ∀ r : ℂ, guardedPhi ρ ℂ (t ∘ (r • permutationTags a₀)) ∈ Algebra.adjoin ℂ {guardedPhi ρ ℂ (t ∘ (I • permutationTags a₀)), i.map Rat.cast} := fun r => by
      rw [sc t r, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _
    refine sub_mem (map_mem_adjoin _ ?_ (h.hcLe2 a₀ a1 (sub_eq_of_eq_add e0.symm ▸ realSpan_le_realSpan_iff.2 (sup_le
      (fun x u => mem_centralizer_iff2.2 fun z v => zc x u z (hULe v)) d.2.2.2.1) hwMem))) (k 2)
    rintro _ (rfl | rfl)
    · exact Set.mem_of_eq_of_mem ((map_guardedPhi _ ρ a₀).trans (by rw [one_smul]; rfl)) (k 1)
    · exact Algebra.subset_adjoin (Or.inr (Matrix.ext fun _ _ => map_ratCast ((t : ℂ →+* ℂ).comp ofRealHom) _))
  have c2 : ∀ t, ∀ x ∈ degreeBlock U, Commute (guardedPhi ρ ℂ x) (c t) := fun t x p => by
    have := commutator_ext_to_complex ((t : ℂ →+* ℂ).comp ofRealHom) (w := (2 : ℝ) • y) (fun x p => (Ab.theta_bracket_realRep h.re (cast_mem_realSpan p)).trans (by
      rw [ad_smul, smul_mulVec, map_smul]; rfl)) x p
    rw [show _ ∘ ((2 : ℝ) • y) = t ∘ ((2 : ℂ) • permutationTags y) from funext fun _ => congrArg t (by simp [permutationTags]), key t 2 x p,
      hom _ (a2 t 2) x p] at this
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -this
  have hCommuteAdjoin : ∀ x ∈ degreeBlock U, ∀ p ∈ Algebra.adjoin ℂ (Set.range c), Commute (guardedPhi ρ ℂ x) p := fun x u p v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t => c2 t x u)
  have hAdjoinComm : ∀ p ∈ Algebra.adjoin ℂ (Set.range c), ∀ q ∈ Algebra.adjoin ℂ (Set.range c), Commute p q := fun p u q v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
        rintro _ (rfl | rfl)
        · exact (hCommuteAdjoin _ (a2 t I) p u).symm
        · exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (Set.forall_mem_range.2 fun t =>
            Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
              rintro _ (rfl | rfl)
              exacts [residue_commutes_complexified h _ (a2 t I), Commute.refl _]))).symm))
  refine And.elim (fun r1 r => ?_) (intersectionSubmodule_centralizer_and_adjoin fx s ((span_le_of_real_mem rk).trans (Submodule.span_le.2 fun _ ⟨ω, o, b, u, e⟩ =>
    Submodule.subset_span (M := G D.L ℂ) ⟨(ω.map (Rat.castHom ℂ)).mulVecLin, b, u, ad_commute_rational o, e⟩)) (μ := fun t : IsIntegralAutomorph => t ∘ (I • permutationTags y)) (a := a)
    (R := restrictLieHom2 hStage8.1 _ hom) (fun x z e => Subtype.ext (inj x.2 z.2 e)) (c := c)
    (fun t => ⟨Set.mem_of_eq_of_mem (sub_eq_of_eq_add (hDecomp t I).2) (hDecomp t I).1, ResidueVector hy t⟩) (fun t => (ht _ inf_le_left
      (fun a p b q => (s.weightedProductSum a (le_sup_left (a := H) p) b q).1) t).elim fun _ l => decomposition_invariant hStage8 s hBlockEq6 t l.1 l.2)
    (fun t => ⟨c1 t, fun x => (c2 t _ x.2).symm⟩) (fun x => residue_commutes_complexified h _ x.2) (fun x => ar ((degreeBlock U).map (guardedPhi ρ ℂ) ⊔
      (Algebra.adjoin ℂ (Set.range c)).toSubmodule) _ (Submodule.mem_sup_right (one_mem (Algebra.adjoin ℂ _))) (fun p u₀ q v₀ => ?_)
        (fun t p u₀ => ?_) ?_ (fun Λ u₀ z v e => ?_) _ x.2) (fun m σ p x q => ?_)
    (d.2.2.2.2.imp fun m ⟨σ, p, q⟩ => ⟨_, sp m σ p, fun x z e => Subtype.ext (q x.2 z.2 e)⟩) (fun W l b k x p => ?_)
    ⟨adLinear D.L ℂ, fun {x y} => ad_bracket_eq_commutator x y⟩ fun x p q => eq_zero_of_trace_orthogonal4 (U := traceOrthogonalCenter y ⊔ 𝔢) hy (fun b u => complexify_mem_iff_mem_real.1 (complexify_ad (L := D.L) y b ▸ Ab.degreeBlock_sup.ge
      (s.bracket_Z.sup₂ s.bracket_E _ (hBlockEq6.le (complexify_mem_iff_mem_real.2 (admissible_minimal_subspace hy).2.2)) _ (Ab.degreeBlock_sup.le (complexify_mem_iff_mem_real.2 u))))) x (fun b u => p b (Ab.degreeBlock_sup.le u))
        fun z u => q z fun b v => u b (Ab.degreeBlock_sup.ge v))
  · exact ⟨semisimple_of_nondegenerate ⟨fun a p b q => (s.weightedProductSum a p.2 b q).1, r1⟩, r.1, r.2.1, fun m σ p x u => Algebra.adjoin_mono
      (by rintro _ ⟨z, v, rfl⟩; exact ⟨z.1, ⟨z.2, v⟩, rfl⟩) (r.2.2 m _ (sp m σ p) ⟨x, u⟩)⟩
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨_, ⟨z, v, rfl⟩, q, v', rfl⟩ := Submodule.mem_sup.1 v₀
    refine Submodule.mem_sup_left ⟨_, hStage8.1 x u z v, (hom x u z v).trans ?_⟩
    linear_combination (norm := noncomm_ring) (hCommuteAdjoin z v p u').eq - (hCommuteAdjoin x u q v').eq - (hAdjoinComm p u' q v').eq
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    refine Set.mem_of_eq_of_mem (map_add (t : ℂ →+* ℂ).mapMatrix _ _) (Submodule.add_mem_sup ⟨_, galois_mem_complexBlock t u, (map_guardedPhi (t : ℂ →+* ℂ) ρ x).symm⟩
      (map_mem_adjoin (t : ℂ →+* ℂ) (B := Algebra.adjoin ℂ (Set.range c)) (Set.forall_mem_range.2 fun t' => Algebra.subset_adjoin ⟨t'.trans t, ?_⟩) u'))
    exact (congrArg (_ - ·) (map_guardedPhi (t : ℂ →+* ℂ) ρ _).symm).trans (map_sub (t : ℂ →+* ℂ).mapMatrix _ _).symm
  · exact Set.mem_of_eq_of_mem (add_sub_cancel _ _).symm (Submodule.add_mem_sup ⟨_, a2 1 2, rfl⟩ (Algebra.subset_adjoin ⟨1, rfl⟩))
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨b, o, q, o', rfl⟩ := Submodule.mem_sup.1 ((sup_assoc (degreeBlock (traceOrthogonalCenter y)) _ _).ge (hBlockEq6.le (h2 v)))
    have k : ∀ z ∈ degreeBlock U, ad D.L ℂ (x - q) *ᵥ z = 0 := fun z r => by
      rw [ad_sub, sub_mulVec, sub_eq_zero]
      refine inj (hStage8.1 x u z r) (hStage8.1 q o' z r) ((hom x u z r).trans (.trans ?_ ((e z r).trans (congrArg _ (s.augmentedCoords.eq o r q)))))
      linear_combination (norm := noncomm_ring) (hCommuteAdjoin z r p u').eq
    obtain rfl := sub_eq_zero.1 (hStage8.2 _ (sub_mem u o') fun z r => by rw [k z r, mulVec_zero])
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨⟨x, u⟩, s.toh (le_sup_left (a := H) v) u
      (Set.mem_of_eq_of_mem (add_sub_cancel_right b x) o), rfl⟩)) (Algebra.adjoin_mono Set.subset_union_right u')
  · obtain ⟨σ', e⟩ := LinearMap.exists_extend (p := degreeBlock U) σ.toLinearMap
    replace e : ∀ x : hbStep hStage8.1, σ' x.1 = σ x := LinearMap.congr_fun e
    refine e x ▸ Algebra.adjoin_mono ?_ (mem_adjoin_of_rep_mem_adjoin h (S := Subtype.val '' (s.logHeight2 : Set (hbStep hStage8.1))) (fun x u => ⟨fun z v => ?_, fun o t => ?_⟩)
      (fun _ ⟨z, _, r⟩ => r ▸ z.2) x.2 (Set.image_comp _ _ _ ▸ q))
    · rintro _ ⟨_, ⟨z, v, rfl⟩, rfl⟩
      exact ⟨z, v, (e z).symm⟩
    · rw [e ⟨x, u⟩, e ⟨z, v⟩]; exact (e ⁅⟨x, u⟩, ⟨z, v⟩⁆).trans (σ.map_lie _ _)
    · exact (congrArg (· ^ 2) (e ⟨_, galois_mem_complexBlock t u⟩)).trans (p _ ⟨t, rfl⟩ _ ((hFixedIff t x u).1 o))
  · have hMemInfComap := fun {x} => Submodule.mem_iInf (x := x) fun t : IsIntegralAutomorph => submoduleComap2 (κ := Fin D.n) (t : ℂ →+* ℂ) W
    refine hMemInfComap.1 (le_of_galois_stable_lie_subspace hAtZero3 d.2.1 (fun u p v q => hMemInfComap.2 fun t => mem_pullback_of_comp_eq (galois_bracket t u v) (b _ (l (hMemInfComap.1 p t)) _ (hMemInfComap.1 q t)))
      (fun t' u p => hMemInfComap.2 fun t => mem_pullback_of_comp_eq (z := t'.trans t ∘ u) rfl (hMemInfComap.1 p (t'.trans t))) (fun u p => hMemInfComap.2 fun t => ?_) p) 1
    have r := galois_mem_complexBlock t (complexify_mem_iff_mem_real.2 (neg_mem (ad_mulVec_mem_of_generators d.2.1.1.2.2 u p.1)))
    refine mem_pullback_of_comp_eq (.trans ?_ (key t 1 _ r)) (b.symm _ (Set.mem_of_eq_of_mem (sc t 1) (W.smul_mem _ (k t))) _ r)
    rw [one_smul, ← monoElt, ← galois_bracket, ← complexify_ad, mulVec_neg, ad_sq_on_pp_eq_neg hy p.2, neg_neg]; rfl

end PureShimura2.BinaryPolynomial2.BoundedRepresentation
