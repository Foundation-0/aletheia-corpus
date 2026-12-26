/- Reading edition
Compares rational subspaces with their l-adic spans and complex images, and shows integral
Galois images commuting with an idempotent are preserved by multiplication, inversion and
transfer.
-/

import P.PureShimura.I.IdempotentCommutingMatrixGroups
import P.PureShimura.G.GaloisKernelsAndSpectrumCounts
import P.PureShimura.P.PadicExponentialAndSmallAutomorphisms
import P.PureShimura.L.LinearFormsIdealizersAndSemisimplicity
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 norm_sub_le_of_le_of_le norm_add_le_of_le4)
variable {n l p : ℕ} [Fact l.Prime] {L : LieLattice2 n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : SquareMatrix n ℂ} {g g' W : SquareMatrix n ℚ_[l]} {U : RationalSubspace n}
  {a b : Vec2 n ℚ_[l]} {𝔰 admissibleSet eligibleB : centralizerSet n ℂ}

theorem comp_ratCast_eq (x : Vec2 n ℚ) : κ ∘ indexMap2 x = permutationTags (countable_algebraicClosure_rat x) := funext fun i => (map_ratCast κ _).trans (Complex.ofReal_ratCast _).symm
theorem comp_mulVec (A : SquareMatrix n ℚ_[l]) (x : Vec2 n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := (mapMatrix_mulVec κ A x).symm
theorem comp_smul5 (c : ℚ_[l]) (x : Vec2 n ℚ_[l]) : κ ∘ (c • x) = κ c • κ ∘ x := funext fun i => map_mul κ _ _
theorem commutator_span_proof (x y : Vec2 n ℚ_[l]) : κ ∘ (x + y) = κ ∘ x + κ ∘ y := funext fun i => map_add κ _ _
theorem comp_ad_mulVec2 (x y : Vec2 n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) := (comp_mulVec _ _).trans (congrArg (· *ᵥ _) (ad_map_ringHom κ x))
theorem hK6 : κ ∘ a = 0 ↔ a = 0 := funext_iff.trans ((forall_congr' fun _ => map_eq_zero κ).trans funext_iff.symm)
theorem ratMatrix_mulVec_cast2 (A : SquareMatrix n ℚ) (x : Vec2 n ℚ) : (toPadicSquareMatrix A : SquareMatrix n ℚ_[l]) *ᵥ indexMap2 x = indexMap2 (A *ᵥ x) := mapMatrix_mulVec (Rat.castHom ℚ_[l]) A x
theorem ad_ratCast_eq_map (x : Vec2 n ℚ) : ad L ℚ_[l] (indexMap2 x) = toPadicSquareMatrix (ad L ℚ x) := (ad_map_ringHom (Rat.castHom ℚ_[l]) x).symm
theorem comp_mem_of_span {T : Set (Vec2 n ℚ_[l])} (S : centralizerSet n ℂ) (h : ∀ x ∈ T, κ ∘ x ∈ S) (m : a ∈ Submodule.span ℚ_[l] T) : κ ∘ a ∈ S :=
  Submodule.span_induction h ((hK6 (κ := κ)).2 rfl ▸ zero_mem S) (fun x y _ _ u v => commutator_span_proof (κ := κ) x y ▸ add_mem u v)
    (fun c x _ u => comp_smul5 (κ := κ) c x ▸ S.smul_mem _ u) m
theorem comp_mem_complexify (m : a ∈ hsCompat l U) : κ ∘ a ∈ degreeBlock U := comp_mem_of_span _ (by rintro _ ⟨x, u, rfl⟩; exact Submodule.subset_span ⟨x, u, (comp_ratCast_eq x).symm⟩) m
theorem mem_padicSpan_iff : a ∈ hsCompat l U ↔ ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ a ∈ U := E7.mem_span_extend_iff_forms
theorem cast_mem_padicSpan {x : Vec2 n ℚ} (m : x ∈ U) : indexMap2 x ∈ hsCompat l U := Submodule.subset_span ⟨x, m, rfl⟩
theorem padicSpan_le {S : centralizerSet n ℚ_[l]} (h : ∀ x ∈ U, indexMap2 x ∈ S) : hsCompat l U ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem cast_mem_stabilizer {A : SquareMatrix n ℚ} (h : ∀ x ∈ U, A *ᵥ x ∈ U) : toPadicSquareMatrix A ∈ diagonal_equalizer_stable (hsCompat l U) :=
  padicSpan_le (S := (hsCompat l U).comap (toPadicSquareMatrix A).mulVecLin) fun x m => by rw [Submodule.mem_comap, mulVecLin_apply, ratMatrix_mulVec_cast2]; exact cast_mem_padicSpan (h x m)
theorem finrank_padicSpan : finrank ℚ_[l] (hsCompat l U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have i : LinearIndependent ℚ_[l] fun j => algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j := linearIndependent_algebraMap_comp_iff.2
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card i, le_antisymm (padicSpan_le fun x m => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => show algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j ∈ hsCompat l U from cast_mem_padicSpan (b j).2))]
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => b.repr ⟨x, m⟩ j, funext fun i => ?_⟩
  have := congrArg (fun y : U => ((y.1 i : ℚ) : ℚ_[l])) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem norm_intMatrix_le_one (A : SquareMatrix n ℤ) : ‖(toPadicSquareMatrix (queryKey A) : SquareMatrix n ℚ_[l])‖ ≤ 1 := (matrix_norm_le_iff zero_le_one).2 fun i j => by
  simpa [toPadicSquareMatrix, queryKey] using Padic.norm_int_le_one (A i j)
theorem norm_natCast_anti_dvd {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)
theorem norm_le_of_prime_pow_dvd {j M : ℕ} (h : l ^ j ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by simpa using norm_natCast_anti_dvd (l := l) h
theorem norm_and_inv_le_one (h : hHeightAux4 L g) : ‖g‖ ≤ 1 ∧ ‖g⁻¹‖ ≤ 1 := ⟨(hNBoundReal zero_le_one).1 h.2.1, (hNBoundReal zero_le_one).1 h.2.2⟩
theorem heightAux_inv (h : hHeightAux4 L g) : hHeightAux4 L g⁻¹ := integralAuto_iff.2 ⟨harm.inv2 h.1.2 (mul_inv_and_inv_mul_of_isUnit h.1.1).1, (norm_and_inv_le_one h).2, g, (mul_inv_and_inv_mul_of_isUnit h.1.1).2, (norm_and_inv_le_one h).1⟩
theorem heightAux_mul (h : hHeightAux4 L g) (h' : hHeightAux4 L g') : hHeightAux4 L (g * g') := integralAuto_iff.2 ⟨harm.mul h.1.2 h'.1.2, (norm_mul_le_of_norm_le_one (norm_and_inv_le_one h).1 _).trans (norm_and_inv_le_one h').1,
  g'⁻¹ * g⁻¹, by rw [mul_assoc, ← mul_assoc g', (mul_inv_and_inv_mul_of_isUnit h'.1.1).1, one_mul, (mul_inv_and_inv_mul_of_isUnit h.1.1).1], (norm_mul_le_of_norm_le_one (norm_and_inv_le_one h').2 _).trans (norm_and_inv_le_one h).2⟩
variable (κ e) in
def commutantSubalgebra : Subalgebra ℚ_[l] (SquareMatrix n ℚ_[l]) where
  carrier := {A | Commute (κ.mapMatrix A) e}
  mul_mem' u v := by show Commute _ e; rw [map_mul]; exact Commute.mul_left u v
  add_mem' u v := by show Commute _ e; rw [map_add]; exact Commute.add_left u v
  algebraMap_mem' c := by
    show Commute _ e
    rw [show κ.mapMatrix (algebraMap _ (SquareMatrix n ℚ_[l]) c) = algebraMap _ _ (κ c) from diagonal_map (map_zero κ)]
    exact Algebra.commutes _ _
variable (L κ e) in
def TaggedIndex (g : SquareMatrix n ℚ_[l]) : Prop := hHeightAux4 L g ∧ g ∈ commutantSubalgebra κ e
theorem TaggedIndex.boundedNormalizedHeight (h : TaggedIndex L κ e g) : boundFn L e (g.map κ) := boundFn_of_commute (h.1.1.1.map κ.mapMatrix) h.2 (isAut_map_ringHom κ h.1.1.2)
theorem TaggedIndex.mul (h : TaggedIndex L κ e g) (h' : TaggedIndex L κ e g') : TaggedIndex L κ e (g * g') := ⟨heightAux_mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem map_inv_of_isUnit2 (h : IsUnit g) : g⁻¹.map κ = (g.map κ)⁻¹ :=
  (inv_eq_right_inv ((map_mul κ.mapMatrix _ _).symm.trans ((congrArg _ (mul_inv_and_inv_mul_of_isUnit h).1).trans (map_one _)))).symm
theorem TaggedIndex.inv2 (h : TaggedIndex L κ e g) : TaggedIndex L κ e g⁻¹ := ⟨heightAux_inv h.1, show Commute (g⁻¹.map κ) e from map_inv_of_isUnit2 (κ := κ) h.1.1.1 ▸ (boundFn_inv h.boundedNormalizedHeight).2.1⟩
theorem TaggedIndex.inner_frame_apply_eq_matrix_sum (unipotentCriterion_holds : UnipotentCriterion) (h : TaggedIndex L κ e g) (h' : TaggedIndex L κ e g') (d : ‖g - g'‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : (g * g'⁻¹).map κ ∈ neatCompatibleMonoid L e :=
  Submonoid.subset_closure ⟨(h.mul h'.inv2).boundedNormalizedHeight, (unipotentCriterion_holds n).1 l κ _ ((hNBoundReal (by positivity)).2 (by
    rw [← (mul_inv_and_inv_mul_of_isUnit h'.1.1.1).1, ← sub_mul]; exact (hProd5 (norm_and_inv_le_one h'.1).2 _).trans d))⟩
theorem commuting_of_small {V : centralizerSet n ℚ_[l]} (h : IsCongruenceAdjointElement L V g) (c : ∀ b ∈ V, ad L ℚ_[l] b ∈ commutantSubalgebra κ e) : TaggedIndex L κ e g :=
  let ⟨v, p, q, r⟩ := A.exists_integral_inverse h
  ⟨integralAuto_iff.2 ⟨h.1, q, v, p, r⟩, by simpa using add_mem (show _ ∈ commutantSubalgebra κ e from NonUnitalAlgebra.adjoin_le
    (S := (commutantSubalgebra κ e).toNonUnitalSubalgebra) (Set.image_subset_iff.2 c) h.2.2) (one_mem _)⟩
theorem logT_three_mul (pp : p.Prime) (hStep16 : 3 < p) {N : ℕ} (h : ¬ p ∣ N) : logT p (3 * N) :=
  ⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three pp).2 hStep16.ne) (pp.coprime_iff_not_dvd.2 h).symm⟩
theorem mem_of_projective_coords {w : ℕ → IntGL n} (h : HasBoundedProjectiveCoords p w W) (pp : p.Prime) (hStep16 : 3 < p) (ne : l ≠ p) (S : Subalgebra ℚ_[l] (SquareMatrix n ℚ_[l]))
    (k : ∀ M, logT p M → toPadicSquareMatrix (queryKey (w M).1) ∈ S) : W ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨j, hj⟩ := (eventually_norm_pow_mul_lt (l := l) 1 e).exists
    have lv := logT_three_mul pp hStep16 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    exact ⟨_, k _ lv, (dist_eq_norm _ _).trans_lt ((((hNBoundReal (norm_nonneg _)).1 (h _ lv)).trans (norm_le_of_prime_pow_dvd (dvd_mul_left _ _))).trans_lt
      (by rwa [mul_one] at hj))⟩)
theorem transfer_after_mul {v : Place2 l} {τ : IsIntegralAutomorph} (d : v.IsProductDecomp τ) (c : eligible L e 𝔰) (c₂ : eligible L e eligibleB) (k : boundFn L e g₀) (m : isTwistedConj L e 𝔰 admissibleSet τ ω g₀)
    (h : TaggedIndex L v.κ e g) (le : eligibleB ≤ admissibleSet.map (g.map v.κ).mulVecLin) : isTwistedConj L e 𝔰 eligibleB τ ω (g.map v.κ * g₀) :=
  ⟨map_eq_of_le c c₂ (boundFn_mul h.boundedNormalizedHeight k) (by rwa [map_mul', m.1]), fun ν u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← m.2 ν u]
    exact funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, show ∀ a, τ (v.κ a) = v.κ a from d]⟩
theorem intervalProjection_le {S : centralizerSet n ℂ} (h : ∀ x ∈ U, e *ᵥ permutationTags (countable_algebraicClosure_rat x) ∈ S) : intervalProjection2 e U ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 h))
theorem ad_mulVec_eq_zero_of_fixed3 (h : BoxInputIndex L g a) (f : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := by
  obtain ⟨m, -, t⟩ := h
  have k : ∀ j : ℕ, g ^ j *ᵥ b = b := fun j => j.rec (by simp) fun j i => by rw [pow_succ, ← mulVec_mulVec, f, i]
  exact tendsto_nhds_unique (((A.anti_fixed_after_exp b).tendsto _).comp t) (tendsto_const_nhds.congr fun j => by
    simp only [Function.comp, smul_mulVec, sub_mulVec, k, one_mulVec, sub_self, smul_zero])
variable {D : Datum2} {𝔱 V : RationalSubspace D.n} {N d E : ℕ} {z t : Vec2 D.n ℤ} {f : Polynomial ℤ} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y x : Vec2 D.n ℝ}
theorem mulBound (h : SemisimpleElementData D 𝔱 N z f d) : tensor2 D.L (indexMap2 (matrixCentralizer z)) = hsCompat l 𝔱 := le_antisymm (fun b m => mem_padicSpan_iff.2 fun φ => (h.ker _).1.2
  ((E7.map_linear_combination φ _ b).symm.trans ((congrArg (φ ∘ ·) ((congrArg (· *ᵥ b) (ad_ratCast_eq_map _)).symm.trans m)).trans (funext fun _ => map_zero φ))))
  (padicSpan_le fun x m => A.mem_tensor_iff2.2 (by rw [ad_ratCast_eq_map, ratMatrix_mulVec_cast2, (h.ker x).1.1 m]; exact funext fun _ => Rat.cast_zero))
variable {v : RulePiece p} {w : ℕ → IntGL D.n} {δ₀ : SquareMatrix D.n ℚ} {e : SquareMatrix D.n ℂ}
theorem tor (ta : FixesCombinedOffsets) (D : Datum2) : ∃ c, ∀ {C : D.ThetaFamilyData} {y V t p} {v : RulePiece p} {E x w 𝔱 δ₀}, HasPrimeLocalData C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ toFamily2 D V ⊔ D.lieCenter V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ SemisimpleElementData D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_centralizer_iff2.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem exists_ladic_alignment_matrix (hIgnore : LocalAlignmentMatrices) (st : BoundedDiagonalTorsion) (hNormSmul : PrimeToPTorsionGeneration) (R : CompatibleLAdicSystem C k y) {σ : hgLe2 k} (G : FrameworkConditions D y V t N) (realSquareMatrix : IsConjugateAtLevel D (toFamily2 D V)) (F : IsEquivariantEmbedding D V e)
    (s : v.σ = σ) (h : HasPrimeLocalData C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, HasBoundedProjectiveCoords p w W ∧ TaggedIndex D.L κ e W ∧
      W ∈ diagonal_equalizer_stable (hsCompat l (toFamily2 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ indexMap2 a = W *ᵥ indexMap2 a) ∧ ∀ M, logT p M → TaggedIndex D.L κ e (toPadicSquareMatrix (queryKey (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - toPadicSquareMatrix (queryKey (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨hStep16, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, hWMem, hWBound, -, -, hWEst⟩ := hIgnore D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ hStep16 (s ▸ m) k l ne
  have hm := fun M q => ((canonical_heights_holds3 D 3).2 _ (((canonical_heights_holds3 D 3).1 _).1 (k.action_entry_compatible M q).1).1).2.2.1
  have h1 : ∀ M, logT p M → ∀ a ∈ toFamily2 D V, queryKey (w M).1 *ᵥ a ∈ toFamily2 D V := fun M q => by
    rw [← ((hNormSmul D).choose_spec y V t N G realSquareMatrix).2.2.1]
    refine (Submodule.span_le (p := (D.shiftDerivation _).comap (queryKey (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, harm.monoElt (hm M q) a b⟩
  have h2 : ∀ M, logT p M → TaggedIndex D.L κ e (toPadicSquareMatrix (queryKey (w M).1)) := fun M q => ⟨integralAuto_iff.2 ⟨isAut_map_ringHom (Rat.castHom ℚ_[l]) (hm M q), norm_intMatrix_le_one _, _,
    (map_mul (ratMatrixCastHom ℚ_[l]) _ _).symm.trans ((congrArg _ (cast_integral_matrix_inv_products (w M)).1).trans (map_one _)), norm_intMatrix_le_one _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.padic_cast_map_eq_complex]; exact ((st D V y G.map9.1.1).2.2 e F).2.2.2.2.2 _ (k.action_entry_compatible M q).1 (h1 M q)⟩
  exact ⟨W, hWMem, ⟨hWBound, mem_of_projective_coords hWMem v.hp.1 hStep16 ne _ fun M q => (h2 M q).2⟩, mem_of_projective_coords hWMem v.hp.1 hStep16 ne _ fun M q => cast_mem_stabilizer (h1 M q), hWEst,
    fun M q => ⟨h2 M q, fun d => ((hNBoundReal (norm_nonneg _)).1 (hWMem M q)).trans (norm_le_of_prime_pow_dvd d)⟩⟩
theorem fin (hPrimeBound11 : GaloisTwistNormalization) {𝔰 eligibleC : centralizerSet D.n ℂ} {K : ComplexSubfield} {a a' : SquareMatrix D.n ℂ} {s : Finset (SquareMatrix D.n ℂ)} (scaleChain : Condition D.L e) (c : eligible D.L e 𝔰)
    (cast_val_of_dvd : ∀ ω ∈ goodSet4 D.L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) (h : ∀ ω ∈ s, boundFn D.L e a ∧ boundFn D.L e a' ∧ ∃ τ ∈ hgLe2 K, ∃ g ∈ neatCompatibleMonoid D.L e,
      isTwistedConj D.L e 𝔰 eligibleC τ ω (a' * g * a)) : GaloisCompatibility D.L e eligibleC K :=
  let ⟨_, m, _⟩ := cast_val_of_dvd 1 (one_mem (stabilizerUnits D.L e 𝔰))
  (hPrimeBound11 _).elim fun _ j => j _ e 𝔰 (killing_det_ne_zero D.mem) scaleChain c eligibleC K a a' (h _ m).1 (h _ m).2.1 fun ω u =>
    let ⟨ω', p, q⟩ := cast_val_of_dvd ω u; let ⟨τ, r, g, t, u⟩ := (h ω' p).2.2
    ⟨τ, r, g, t, u.1, fun ν i => (u.2 ν i).trans (by rw [q ν i.1])⟩
end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
