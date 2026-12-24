/- Reading edition
Analyses special points through commuting adjoint elements and Galois actions on cosines
and sines, proving rational stabilizers are dense near the identity and that rational
automorphisms form a group.
-/

import P.PureShimura.A.AnalyticAndGaloisHypotheses
import P.PureShimura.G.GaloisDensityAndEigenvectorLemmas
import P.PureShimura.S.SpecialPointDensityCriterion
import P.PureShimura.C.CompactBallsAndContractibilityInDomain

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.scaleFactor5.SpecialPointStructure
open Matrix Complex Filter Topology PureShimura2.L
variable {n : ℕ} {L : LieLattice2 n} {D : Datum2} {y : Vec2 D.n ℝ}

theorem ad_map_ringHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem modularAction {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : SquareMatrix n R) (x : Vec2 n R) :
    φ ∘ (M *ᵥ x) = M.map φ *ᵥ (φ ∘ x) := by
  exact funext fun i => φ.map_mulVec M x i
theorem ResidueVector (φ : ℂ →+* ℂ) {w : Vec2 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) : ad L ℂ (φ ∘ w) ^ 3 = -ad L ℂ (φ ∘ w) := by
  have := congrArg φ.mapMatrix h
  rwa [map_pow, map_neg, RingHom.mapMatrix_apply, ad_map_ringHom] at this
theorem realMatrix_injective : Function.Injective (realMatrix : SquareMatrix n ℚ → SquareMatrix n ℝ) := by
  exact map_injective Rat.cast_injective
theorem stabilizer_proj_eq_of_cond_indep {w w' : Vec2 n ℝ} (h : ad L ℝ w *ᵥ w' = 0) :
    ad L ℂ (permutationTags w) * ad L ℂ (permutationTags w') = ad L ℂ (permutationTags w') * ad L ℂ (permutationTags w) := by
  rw [← sub_eq_zero, ← ad_bracket_eq_commutator, ad_complexify w, ← complexify_mulVec2, h]
  exact ad_zero
theorem real_ceiling_bound {y : Vec2 n ℝ} (p : y ∈ periodPoints2 L) {w : Vec2 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) (c : ad L ℝ (re ∘ w) *ᵥ (im ∘ w) = 0)
    (k : ad L ℝ y *ᵥ (im ∘ w) = 0) : w = permutationTags (re ∘ w) := by
  have h' := ResidueVector (starRingEnd ℂ) h
  have e : w = permutationTags (re ∘ w) + I • permutationTags (im ∘ w) := funext fun i => by simp [permutationTags, mul_comm I]
  have e' : starRingEnd ℂ ∘ w = permutationTags (re ∘ w) - I • permutationTags (im ∘ w) := funext fun i => Complex.ext (by simp [permutationTags]) (by simp [permutationTags])
  replace c := stabilizer_proj_eq_of_cond_indep c
  generalize re ∘ w = a at *
  generalize im ∘ w = q at *
  have s : (ad L ℝ q)ᵀ * extendModuli L y = -(extendModuli L y * ad L ℝ q) := by
    have c := ad_bracket_eq_commutator (L := L) y q
    rw [k, ad_zero] at c
    simp only [extendModuli, twistMatrix, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (killingMatrix2 L ℝ * (c * ad L ℝ y + ad L ℝ y * c)) -
      ad_transpose_killing (L := L) q * (1 + 2 * ad L ℝ y ^ 2)
  have z : ∀ (r : ℝ) x, ad L ℝ q *ᵥ x = r • x → r • x = 0 := fun r x a => by_contra fun n => by
    have b := (hodgeMetric_posDef2 p).dotProduct_mulVec_pos (right_ne_zero_of_smul n)
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ x) s
    simp only [← mulVec_mulVec, neg_mulVec, dotProduct_mulVec x (ad L ℝ q)ᵀ, vecMul_transpose, a, mulVec_smul, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    exact mul_ne_zero (left_ne_zero_of_smul n) b.ne' (by rw [star_trivial]; linarith)
  rw [e', ad_sub, ad_smul] at h'
  rw [e, ad_add, ad_smul] at h
  have : ad L ℂ (permutationTags q) = 0 := matrix_eq_of_eq_on_joint_eigenvectors (h := fun b : Bool => ad L ℂ (permutationTags a) + (if b then I else -I) • ad L ℂ (permutationTags q))
    (fun b => ⟨by cases b <;> simpa only [if_true, if_false, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg], fun b' => by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c]; module⟩) fun ε v hWitness => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ε.1 true - ε.1 false = 2 * I * r := ⟨(ε.1 true - ε.1 false).im / 2, by
      rcases degree_blockSum_ge (ε.2 true) with a | a | a <;> rcases degree_blockSum_ge (ε.2 false) with b | b | b <;> rw [a, b] <;>
        apply Complex.ext <;> norm_num⟩
    have t : ad L ℂ (permutationTags q) *ᵥ v = (r : ℂ) • v := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      have a := hWitness true
      have b := hWitness false
      simp only [if_true, if_false, Bool.false_eq_true, add_mulVec, smul_mulVec] at a b
      linear_combination (norm := module) a - b + hr • v)
    rw [t, zero_mulVec]
    rw [ad_complexify] at t
    have t1 := z r (re ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun t i))
    have t2 := z r (im ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun t i))
    exact funext fun i => Complex.ext (by simpa using congrFun t1 i) (by simpa using congrFun t2 i)
  rw [e, eq_zero_of_ad_eq_zero p this, smul_zero, add_zero]

theorem eventual_base_mem (h : D.IsSpecialPoint y) : ∃ (Y : Type) (_ : Fintype Y) (w : Y → Vec2 D.n ℝ) (a₀ : Y) (π : ℂ ≃+* ℂ → Y ≃ Y), w a₀ = y ∧
    Function.Injective w ∧ (∀ a, w a ∈ project2 (D.partner y)) ∧ (∀ a, D.complexAdjoint (w a) ^ 3 = -D.complexAdjoint (w a) ∧
      ∀ b, D.complexAdjoint (w a) * D.complexAdjoint (w b) = D.complexAdjoint (w b) * D.complexAdjoint (w a)) ∧ ∀ (σ : ℂ ≃+* ℂ) a i, σ (w a i) = w (π σ a) i := by
  have p : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h.1
  have m := (admissible_minimal_subspace h.1).2.2
  have ci : Function.Injective (permutationTags : Vec2 D.n ℝ → _) := fun a b e => funext fun i => ofReal_injective (congrFun e i)
  let Y := {w : Vec2 D.n ℝ // w ∈ project2 (D.partner y) ∧ D.complexAdjoint w ^ 3 = -D.complexAdjoint w}
  have c : ∀ a : Y, D.complexAdjoint a ^ 3 = -D.complexAdjoint a ∧ ∀ b : Y, D.complexAdjoint a * D.complexAdjoint b = D.complexAdjoint b * D.complexAdjoint a :=
    fun a => ⟨a.2.2, fun b => stabilizer_proj_eq_of_cond_indep (ad_eq_zero_of_shift_bot h.2 _ a.2.1 _ b.2.1)⟩
  have := finite_of_injective_commuting c fun a b e => Subtype.ext (ci (ad_injective p e))
  have k : ∀ (σ : ℂ ≃+* ℂ) (a : Y), ∃ b : Y, ∀ i, σ (a.1 i) = b.1 i := fun σ a => by
    have r : ∀ f : ℂ →+ ℝ, f ∘ (σ : ℂ →+* ℂ) ∘ permutationTags a.1 ∈ project2 (D.partner y) := fun f => mem_real_span_iff_rho_add_central.2 fun φ => mem_real_span_iff_rho_add_central.1 a.2.1
      (φ ∘ₗ (f.comp ((σ : ℂ →+* ℂ).comp ofRealHom).toAddMonoidHom).toRatLinearMap)
    have c := ResidueVector (σ : ℂ →+* ℂ) a.2.2
    have e := real_ceiling_bound p c (ad_eq_zero_of_shift_bot h.2 _ (r reAddGroupHom) _ (r imAddGroupHom)) (ad_eq_zero_of_shift_bot h.2 _ m _ (r imAddGroupHom))
    exact ⟨⟨_, r reAddGroupHom, by rw [e] at c; exact c⟩, congrFun e⟩
  choose π hπ using k
  exact ⟨Y, .ofFinite Y, (·.1), ⟨y, m, ad_complex_cube p⟩, fun σ => .ofBijective (π σ) (Finite.injective_iff_bijective.1
    fun a b e => Subtype.ext (ci (funext fun i => σ.injective ((hπ σ a i).trans (e ▸ (hπ σ b i).symm))))), rfl,
    Subtype.val_injective, fun a => a.2.1, c, hπ⟩

theorem nsmul_eq_zero_of_mem_kernel {x : Vec2 D.n ℚ} : D.Sub (LinearMap.ker (ad D.L ℚ x).mulVecLin) ∧ ∀ y, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0 →
    y ∈ project2 (LinearMap.ker (ad D.L ℚ x).mulVecLin) := by
  refine ⟨fun a (c : ad D.L ℚ x *ᵥ a = 0) b (d : ad D.L ℚ x *ᵥ b = 0) => show ad D.L ℚ x *ᵥ _ = 0 by
    rw [base_scale_input, c, d, ad_zero, zero_mulVec, mulVec_zero, add_zero], fun y k => mem_real_span_iff_rho_add_central.2 fun φ => show ad D.L ℚ x *ᵥ _ = 0 from ?_⟩
  rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, k, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem basisChange_iff_entrywise {α : SquareMatrix D.n ℚ} : D.EquivariantBasisChanges D α ↔ EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realMatrix α) := by
  exact ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (basis_change_bijective_surjective h).1.2), realMatrix_mul_ad_eq_ad_mul h.2.2⟩, h.2.2.2⟩,
    fun ⟨⟨u, a⟩, b⟩ => ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => u.ne_zero
      (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))))).trans (Fintype.card_fin _), rfl, fun x => realMatrix_injective (by
        rw [ratMatrixToReal_mul, ratMatrixToReal_mul, ← ad_rat_cast_real, ← ad_rat_cast_real, a, realMatrix_mulVec_cast]), b⟩⟩
theorem exp_ad_rational_auto_fixes (h : D.IsSpecialPoint y) {Z : Vec2 D.n ℝ} (m : Z ∈ project2 (D.partner y)) {α : SquareMatrix D.n ℚ} (e : realMatrix α = NormedSpace.exp (ad D.L ℝ Z)) :
    padicGL D α ∧ realMatrix α *ᵥ y = y := by
  have fx : ∀ v, ad D.L ℝ Z *ᵥ v = 0 → realMatrix α *ᵥ v = v := fun v k => by
    rw [e, (N.MatrixExponential.exp_properties.1 _ _).1 0 v (k.trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  refine ⟨⟨basisChange_iff_entrywise.2 (e ▸ exp_ad_preserves_domain D Z), fun x k => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((realMatrix_mulVec_cast α x).symm.trans (fx _ ?_)) i)⟩, fx _ (ad_eq_zero_of_shift_bot h.2 _ m _ (admissible_minimal_subspace h.1).2.2)⟩
  have : D.partner y ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := sInf_le ⟨nsmul_eq_zero_of_mem_kernel.1, nsmul_eq_zero_of_mem_kernel.2 y (k y h.1)⟩
  rw [ad_mul_vec_antisymm, neg_eq_zero]
  exact ad_mulVec_mem_of_generators (W := ⊥) (fun a c => (ad_cast_mulVec_cast x a).trans ((congrArg countable_algebraicClosure_rat (this c)).trans (funext fun _ => Rat.cast_zero))) Z m

def liftArgumentPerm (σ : ℂ ≃+* ℂ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | σ (Real.cos p.1) = Real.cos p.2 ∧ σ (Real.sin p.1) = Real.sin p.2}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul,
      map_add, map_sub, map_mul, a.1, a.2, b.1, b.2, and_self]
  zero_mem' := by simp
  neg_mem' a := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, map_neg, a.1, a.2, and_self]
section
variable {Y : Type} [Fintype Y] {N : Matrix Y Y ℤ} {t : Y → ℝ}
theorem galois_cos_sin_linear_comb {σ : ℂ ≃+* ℂ} {π : Y ≃ Y} (n : ∀ a a', N (π a) (π a') = N a a') (c : ∀ a, σ (Real.cos (t a)) = Real.cos (t (π a)))
    (s : ∀ a, σ (Real.sin (t a)) = Real.sin (t (π a))) (a : Y) :
    σ (Real.cos ((N.map Int.cast).mulVecLin t a)) = Real.cos ((N.map Int.cast).mulVecLin t (π a)) ∧
      σ (Real.sin ((N.map Int.cast).mulVecLin t a)) = Real.sin ((N.map Int.cast).mulVecLin t (π a)) := by
  have k : ∀ a, (t a, t (π a)) ∈ liftArgumentPerm σ := fun a => ⟨c a, s a⟩
  have : ∑ a', N a a' • (t a', t (π a')) ∈ liftArgumentPerm σ := sum_mem fun a' _ => (liftArgumentPerm σ).zsmul_mem (k a') _
  rwa [show ∑ a', N a a' • (t a', t (π a')) = ((N.map Int.cast).mulVecLin t a, (N.map Int.cast).mulVecLin t (π a)) from
    Prod.ext (by simp [Prod.fst_sum, mulVec, dotProduct]) (by
      simp only [Prod.snd_sum, Prod.smul_snd, zsmul_eq_mul (t _), ← n a]
      exact π.sum_comp fun a' => (N (π a) a' : ℝ) * t a')] at this
variable (N t) in
theorem exp_sum_split (ε ε' : Y → ℂ) : exp (∑ a, (N.map Int.cast).mulVecLin t a * ε a) =
    exp (∑ a', t a' * ∑ a, N a a' * (ε a - ε' a)) * exp (∑ a, (N.map Int.cast).mulVecLin t a * ε' a) := by
  refine (congrArg exp (sub_eq_iff_eq_add.1 ?_)).trans (exp_add _ _)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, mulVecLin_apply, mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul,
    ofReal_intCast]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
theorem tor (a2 : Siegel2.F.GaloisTransitivity) (h : D.IsSpecialPoint y) : (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ (Y : Type) (_ : Fintype Y)
    (Z : (Y → ℝ) →ₗ[ℝ] Vec2 D.n ℝ) (Λ : Set (Y → ℝ)), y ∈ LinearMap.range Z ∧ (∀ t, Z t ∈ project2 (D.partner y)) ∧ Dense Λ ∧
    (∀ t ∈ Λ, ∃ α, realMatrix α = NormedSpace.exp (ad D.L ℝ (Z t))) ∧
    (∃ x ∈ D.partner y, ∀ t α, realMatrix α = NormedSpace.exp (ad D.L ℝ (Z t)) → α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}) ∧ ∀ x ∈ D.partner y,
      ∃ (N : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (U : Set (Y → ℝ)), IsOpen U ∧ Dense U ∧ (∀ t ∈ Λ, N t ∈ Λ) ∧ ∀ t ∈ U, ∀ α,
        realMatrix α = NormedSpace.exp (ad D.L ℝ (Z (N t))) → Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x} := by
  classical
  obtain ⟨Y, _, w, a₀, π, baseIndicator, wi, hWInj, c, hπ⟩ := eventual_base_mem h
  refine ⟨fun i => isAlgebraic_of_countable_orbit a2 (Set.countable_range fun a => (w a i : ℂ)) fun σ => ⟨_, baseIndicator ▸ (hπ σ a₀ i).symm⟩, ?_⟩
  let K : Subring (Y → ℝ) := ⨅ (σ : ℂ ≃+* ℂ) (a : Y), RingHom.eqLocus ((σ : ℂ →+* ℂ).comp (ofRealHom.comp
    (Pi.evalRingHom (fun _ => ℝ) a))) (ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) (π σ a)))
  have hK : ∀ b, b ∈ K ↔ ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a) := fun b => by
    simp only [K, Subring.mem_iInf]; rfl
  clear_value K
  have hConstMem : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K := fun r => (hK _).2 fun σ _ => by rw [ofReal_ratCast, map_ratCast]
  have hSeparate := of_local_separation K hConstMem fun a b e =>
    (Function.ne_iff.1 (wi.ne e)).elim fun i e => ⟨fun a => w a i, (hK _).2 fun σ a => hπ σ a i, e⟩
  obtain ⟨Λ, hLatticeAux, hΛ⟩ := lam K hSeparate fun f m => (hK _).2 fun σ a => by
    rw [Pi.inv_apply, Pi.inv_apply, ofReal_inv, ofReal_inv, map_inv₀, (hK _).1 m]
  have := hwValid Y
  have hCastMap : ∀ B : SquareMatrix D.n ℚ, B.map (Rat.cast : ℚ → ℂ) = (realMatrix B).map ofReal := fun B =>
    Matrix.ext fun i j => (ofReal_ratCast _).symm
  have sZ : ∀ (t : Y → ℝ) (ε : LaurentPoly Y) v, (∀ a, D.complexAdjoint (w a) *ᵥ v = ε.1 a • v) →
      (ad D.L ℝ (Fintype.linearCombination ℝ w t)).map ofReal *ᵥ v = (∑ a, t a * ε.1 a) • v := fun t ε v hWitness => by
    rw [← ad_complexify, show permutationTags (Fintype.linearCombination ℝ w t) = ∑ a, (t a : ℂ) • permutationTags (w a) from funext fun i => by
      simp [permutationTags, Fintype.linearCombination_apply], ad_sum, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [ad_smul, smul_mulVec, ← smul_smul, ← hWitness]; rfl
  have height_mul2 : ∀ t, Fintype.linearCombination ℝ w t ∈ project2 (D.partner y) := fun t => sum_mem fun a _ => Submodule.smul_mem _ _ (hWInj a)
  have z0 : Fintype.linearCombination ℝ w (Pi.single a₀ 1) = y := by simp [baseIndicator]
  have r2 : ∀ b ∈ K, ∃ x, countable_algebraicClosure_rat x = Fintype.linearCombination ℝ w b := fun b hb => by
    choose x hx using fun i => rational_of_galois_fixed a2 (c := (Fintype.linearCombination ℝ w b i : ℝ)) fun σ => by
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul,
        map_sum, map_mul, hπ, (hK _).1 hb]
      exact (π σ).sum_comp fun a => (b a : ℂ) * w a i
    exact ⟨x, funext fun i => ofReal_injective ((ofReal_ratCast _).trans (hx i))⟩
  have s1 := fun t α (e : realMatrix α = _) ε v hWitness => (congrArg (· *ᵥ v) ((hCastMap α).trans (congrArg (·.map ofReal) e))).trans
    (exp_mulVec_of_eigenvector2 _ (sZ t ε v hWitness))
  have s2 := fun b x (e : countable_algebraicClosure_rat x = _) ε v hWitness => (congrArg (· *ᵥ v) ((hCastMap _).trans (congrArg (·.map ofReal)
    ((ad_rat_cast_real x).symm.trans (congrArg (ad D.L ℝ) e))))).trans (sZ b ε v hWitness)
  refine ⟨Y, inferInstance, Fintype.linearCombination ℝ w, Λ, ⟨_, z0⟩, height_mul2, hLatticeAux, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · have k : ∀ σ : ℂ ≃+* ℂ, ((NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal).map (σ : ℂ →+* ℂ) =
        (NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal := fun σ => matrix_eq_of_eq_on_joint_eigenvectors c fun ε v hWitness => by
      obtain ⟨v, rfl⟩ : ∃ u, v = (σ : ℂ →+* ℂ) ∘ u := ⟨σ.symm ∘ v, funext fun i => (σ.apply_symm_apply _).symm⟩
      let ε' : LaurentPoly Y := ⟨fun a => σ.symm (ε.1 (π σ a)), fun a => by rw [← map_pow, ε.2, map_neg]⟩
      rw [exp_mulVec_of_eigenvector2 _ (sZ t ε _ hWitness), ← modularAction, exp_mulVec_of_eigenvector2 _ (sZ t ε' v fun a => funext fun i => σ.injective ?_)]
      · refine funext fun i => (map_mul σ _ _).trans (congrArg (· * σ (v i)) ?_)
        rw [exp_sum, exp_sum, map_prod, ← (π σ).prod_comp fun a => exp (t a * ε.1 a)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [exp_mul_of_cube_eq_neg (ε.2 _), exp_mul_of_cube_eq_neg (ε'.2 a)]
        simp only [ε', map_add, map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply, (hK _).1 ((hΛ t).1 ht).1 σ a,
          (hK _).1 ((hΛ t).1 ht).2 σ a]
      · refine (congrFun (modularAction (σ : ℂ →+* ℂ) _ v) i).trans ?_
        rw [Datum2.complexAdjoint, ad_map_ringHom, show (σ : ℂ →+* ℂ) ∘ permutationTags (w a) = permutationTags (w (π σ a)) from funext (hπ σ a), ← Datum2.complexAdjoint, hWitness]
        simp [ε']
    choose α hα using fun i j => rational_of_galois_fixed a2 fun σ => congrFun (congrFun (k σ) i) j
    exact ⟨of α, Matrix.ext fun i j => ofReal_injective ((ofReal_ratCast _).trans (hα i j))⟩
  · obtain ⟨U, u1, hLeMul3, hMemCover2⟩ := gen fun p : LaurentPoly Y × LaurentPoly Y => p.1.1 - p.2.1
    obtain ⟨b, k, m⟩ := hSeparate.exists_mem_open u1 hLeMul3.nonempty
    obtain ⟨x, e⟩ := r2 b k
    refine ⟨x, cast_mem_realSpan_iff.1 (e ▸ height_mul2 b), fun t α a => adjoin_eq_ev c (fun ε ε' s => ?_) (fun ε v hWitness => ⟨s2 b x e ε v hWitness, s1 t α a ε v hWitness⟩)
      (Algebra.self_mem_adjoin_singleton ℚ α)⟩
    rw [sub_eq_zero.1 (hMemCover2 b m (ε, ε') (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self, exp_zero]))]
  let V : RationalSubspace D.n := ⟨⟨⟨{x | ∃ b ∈ K, countable_algebraicClosure_rat x = Fintype.linearCombination ℝ w b}, fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', add_mem p p',
    by rw [ratCast_add, map_add, q, q']⟩⟩, 0, zero_mem _, (funext fun _ => Rat.cast_zero).trans (map_zero _).symm⟩,
    fun r x ⟨b, p, q⟩ => ⟨(r : ℝ) • b, mul_mem (hConstMem r) p, by rw [map_smul, ← q]; exact funext fun _ => Rat.cast_mul _ _⟩⟩
  obtain ⟨b, k, e⟩ := (sInf_le ⟨fun a ⟨b, _, q⟩ a' ⟨b', _, q'⟩ => cast_mem_realSpan_iff.1 (by
    rw [← ad_cast_mulVec_cast, q, q', ad_eq_zero_of_shift_bot h.2 _ (height_mul2 b) _ (height_mul2 b')]; exact zero_mem _), z0 ▸ (project2 V).closed_of_finiteDimensional.closure_subset
      (map_mem_closure (LinearMap.continuous_of_finiteDimensional _) (hSeparate _) fun b k => (r2 b k).elim fun x e =>
        e ▸ cast_mem_realSpan ⟨b, k, e⟩)⟩ : D.partner y ≤ V) hx
  obtain ⟨N, n1, hNSpec⟩ := exists_integer_relation_matrix a2 ((hK b).1 k)
  obtain ⟨U, u1, hLeMul3, hMemCover2⟩ := gen fun (p : LaurentPoly Y × LaurentPoly Y) a' => ∑ a, N a a' * (p.1.1 a - p.2.1 a)
  refine ⟨(N.map (Int.cast : ℤ → ℝ)).mulVecLin, U, u1, hLeMul3, fun t ht => ?_, fun t ht α a => ?_⟩
  · have := fun σ => galois_cos_sin_linear_comb (n1 σ) ((hK _).1 ((hΛ t).1 ht).1 σ) ((hK _).1 ((hΛ t).1 ht).2 σ)
    exact (hΛ _).2 ⟨(hK _).2 fun σ a => (this σ a).1, (hK _).2 fun σ a => (this σ a).2⟩
  have s := fun ε ε' : LaurentPoly Y => exp_sum_split N t ε.1 ε'.1
  refine le_antisymm (adjoin_eq_ev c (fun ε ε' p => ?_) fun ε v hWitness => ⟨s2 b x e ε v hWitness, s1 _ α a ε v hWitness⟩)
    (adjoin_eq_ev c (fun ε ε' p => (hNSpec ε ε').2 (congrFun (hMemCover2 t ht (ε, ε') ?_))) fun ε v hWitness => ⟨s1 _ α a ε v hWitness, s2 b x e ε v hWitness⟩)
  · simp only [s ε ε', (hNSpec ε ε').1 p, mul_zero, Finset.sum_const_zero, exp_zero, one_mul]
  · exact (mul_eq_right₀ (exp_ne_zero _)).1 ((s ε ε').symm.trans p)

theorem special_point_stabilizer_dense (a2 : Siegel2.F.GaloisTransitivity) (h : D.IsSpecialPoint y) : (∀ x ∈ D.partner y, ∀ O ∈ 𝓝 (1 : SquareMatrix D.n ℝ), ∃ α, SubmoduleReindexing D α y x ∧ realMatrix α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (realMatrix '' {α | ∃ x ∈ D.partner y, EuclideanPlane D α y x}) := by
  obtain ⟨-, Y, _, Z, Λ, ⟨t₀, z0⟩, height_mul2, hLatticeAux, r1, ⟨x₀, m, r2⟩, hTorsion⟩ := tor a2 h
  have cF := (N.MatrixExponential.exp_properties.2 D).1.comp Z.continuous_of_finiteDimensional
  refine ⟨fun x hx O o => ?_, fun s => ?_⟩
  · obtain ⟨N, U, u1, hLeMul3, n, k⟩ := hTorsion x hx
    obtain ⟨t, a, c, d⟩ := hLatticeAux.exists_mem_open (isOpen_interior.inter u1) (hLeMul3.inter_open_nonempty _ isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 ((cF.comp N.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds (t := O)
        (by simpa [ad_zero] using o))⟩)
    obtain ⟨α, e⟩ := r1 _ (n t a)
    exact ⟨α, ⟨(exp_ad_rational_auto_fixes h (height_mul2 _) e).1, h, (exp_ad_rational_auto_fixes h (height_mul2 _) e).2, hx, k t d α e⟩, e ▸ (interior_subset c :)⟩
  · rw [show s • y = Z (s • t₀) by rw [map_smul, z0]]
    exact map_mem_closure (f := fun t => NormedSpace.exp (ad D.L ℝ (Z t))) cF (hLatticeAux _) fun t a => (r1 t a).imp fun α e =>
      ⟨⟨x₀, m, (exp_ad_rational_auto_fixes h (height_mul2 _) e).1, (exp_ad_rational_auto_fixes h (height_mul2 _) e).2, r2 t α e⟩, e⟩

section
variable {g g' : SquareMatrix D.n ℚ}
theorem mul_inv_self_of_auto (h : padicGL D g) : g * g⁻¹ = 1 := by
  exact mul_nonsing_inv g (Ne.isUnit fun z => (basisChange_iff_entrywise.1 h.1).1.1.ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero])))
theorem inv_mem3 (h : padicGL D g) : padicGL D g⁻¹ := by
  have e := mul_inv_self_of_auto h
  have e' := (ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix e).trans realMatrix_one)
  refine ⟨basisChange_iff_entrywise.2 ⟨⟨isUnit_det_of_left_inverse e', harm.inv2 (basisChange_iff_entrywise.1 h.1).1.2 e'⟩, fun y hy => ?_⟩, fun x k => ?_⟩
  · obtain ⟨x, m, rfl⟩ := (basis_change_bijective_surjective h.1).2 hy
    rwa [mulVec_mulVec, mul_eq_one_comm.1 e', one_mulVec]
  · conv_lhs => rw [← h.2 x k, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
theorem auto_mul (h : padicGL D g) (h' : padicGL D g') : padicGL D (g * g') := by
  obtain ⟨⟨a, b⟩, c⟩ := basisChange_iff_entrywise.1 h.1
  obtain ⟨⟨a', b'⟩, c'⟩ := basisChange_iff_entrywise.1 h'.1
  exact ⟨basisChange_iff_entrywise.2 (ratMatrixToReal_mul g g' ▸ ⟨⟨det_mul (realMatrix g) _ ▸ a.mul a', harm.mul b b'⟩, fun y m => mulVec_mulVec y _ (realMatrix g') ▸ c _ (c' y m)⟩),
    fun x k => by rw [← mulVec_mulVec, h'.2 x k, h.2 x k]⟩
theorem conj_stabilizer (h : padicGL D g) {x : Vec2 D.n ℚ} (k : SubmoduleReindexing D g' y x) : SubmoduleReindexing D (g * g' * g⁻¹) (realMatrix g *ᵥ y) (g *ᵥ x) := by
  obtain ⟨adjoint_pairs_of_chart_bounds, hk_add_two, hLower, hFirstTerm, hMulLe⟩ := k
  have e := mul_inv_self_of_auto h
  have e' := mul_eq_one_comm.1 e
  have m := (lie_domain_transport_by_isomorphism2 D D g _ y h.1 (compatible_of_admissible (admissible_minimal_subspace hk_add_two.1))).2.2.2.1
  refine ⟨auto_mul (auto_mul h adjoint_pairs_of_chart_bounds) (inv_mem3 h), ⟨h.1.2.2.2 y hk_add_two.1, Submodule.span_eq_bot.2 ?_⟩, by
    rw [mulVec_mulVec, ← ratMatrixToReal_mul, mul_assoc, e', mul_one, ratMatrixToReal_mul, ← mulVec_mulVec, hLower], m ▸ ⟨x, hFirstTerm, rfl⟩, ?_⟩
  · rw [m]
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact (harm.monoElt h.1.2.2.1 a b).symm.trans (by rw [Submodule.span_eq_bot.1 hk_add_two.2 _ ⟨a, p, b, q, rfl⟩, mulVec_zero])
  · let φ := AlgHom.ofLinearMap (LinearMap.mulLeftRight ℚ (g, g⁻¹)) ((congrArg (· * g⁻¹) (mul_one g)).trans e) fun a b => by
      simp only [LinearMap.mulLeftRight_apply]
      linear_combination (norm := noncomm_ring) -(g * a * e' * b * g⁻¹)
    rw [harm.ad_mulVec_eq_conj h.1.2.2.1 e]
    exact (φ.map_adjoin_singleton _).symm.trans ((congrArg (Subalgebra.map φ) hMulLe).trans (φ.map_adjoin_singleton _))
end

theorem jacobian_det_ne_zero_of_relations (h : y ∈ D.X) {W : Submodule ℝ (Vec2 D.n ℝ)} (e : ∀ᶠ x in 𝓝[D.X] y, x - y ∈ W) : D.pp y ≤ W := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, f1, f2⟩ := hasStrictFDerivAt_exp_action (adLinear D.L ℝ) 0 y
  simp only [zero_mulVec, add_zero, zero_add] at f1 f2
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have t : Tendsto (fun v => NormedSpace.exp (adLinear D.L ℝ v) *ᵥ y) (𝓝 0) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using f2.continuousAt.tendsto, .of_forall fun v => exp_ad_mem_hermitianDomain v h⟩
  have := (l.toContinuousLinearMap.hasFDerivAt.comp 0 f2.hasFDerivAt).unique ((hasFDerivAt_const (l y) 0).congr_of_eventuallyEq
    ((t.eventually e).mono fun v k => sub_eq_zero.1 ((map_sub l _ _).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl _ k))))
  rw [mulVecLin_apply, ad_mul_vec_antisymm, map_neg, ad_eq_ad_linear, ← f1, neg_eq_zero]
  exact congrArg (· w) this
theorem mem_reduce_of_le (h : y ∈ D.X) {U : RationalSubspace D.n} (s : D.Sub U) (p : D.pp y ≤ project2 U) : y ∈ project2 U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  have u := (killing_det_ne_zero (R := ℝ) D.mem).isUnit
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, l v = v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z := ⟨(killingMatrix2 D.L ℝ)⁻¹ *ᵥ fun i => l (Pi.single i 1), fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _⟩
  have k : killingMatrix2 D.L ℝ * (ad D.L ℝ y * ad D.L ℝ z * ad D.L ℝ y) = killingMatrix2 D.L ℝ * 0 := matrix_ext_of_dot_mul_vec fun a b => by
    have := (Submodule.mem_dualAnnihilator l).1 hl _ (realSpan_isSub s _ (p ⟨b, rfl⟩) _ (p ⟨a, rfl⟩))
    change l (ad D.L ℝ (ad D.L ℝ y *ᵥ b) *ᵥ ad D.L ℝ y *ᵥ a) = 0 at this
    rw [hz, killing_ad_mulVec_left, ad_mul_vec_antisymm _ z, killing_ad_mulVec_left] at this
    simpa [← mulVec_mulVec, mulVec_neg] using this
  replace k := congrArg (fun M => (ad D.L ℝ y * M).trace) (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel k)
  simp only [mul_zero, trace_zero] at k
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← pow_three', (mem_periods_of_mem_domain h).1, neg_mul, trace_neg, neg_eq_zero] at k
  rw [hz, killing_eq_trace_ad_mul, k]

theorem special_point_properties_hold (a2 : Siegel2.F.GaloisTransitivity) (lv : F.CanonicalHeights2) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (c2 : F.hTwoLeC) : SpecialPointStructure2 := by
  refine fun D => ⟨fun y h => ⟨(tor a2 h).1, special_point_stabilizer_dense a2 h⟩, fun g h => ⟨inv_mem3 h, basisChange_iff_entrywise.1 h.1, fun _ => auto_mul h,
    fun _ _ _ => conj_stabilizer h⟩, fun γ m => ?_, fun c h Z m => ?_, fun U t e c h => ?_⟩
  · have hBaseMem : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
    have a := (((lv D 3).1 γ).1 m).1
    obtain ⟨U, -, t, e⟩ := (minLie D ⊤ _).1 ⟨hBaseMem, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
    replace e : D.subspaceSlice U D.y₀ = D.X := e.trans (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_realSpan_top)
    refine ⟨(lv D 3).2 γ a, fun x k => (c2 D U _ γ m t (e ▸ a.2)).2 x (mem_centralizer_iff2.2 fun u hu => ?_)⟩
    rw [ad_mul_vec_antisymm, neg_eq_zero]
    exact ((minLie D U _).2 t).2.2 _ _ (compatible_of_admissible ⟨hBaseMem, nsmul_eq_zero_of_mem_kernel.1, nsmul_eq_zero_of_mem_kernel.2 _ (k _ hBaseMem)⟩)
      (fun v b => ⟨b.1, sub_mem (nsmul_eq_zero_of_mem_kernel.2 _ (k _ b.1)) (nsmul_eq_zero_of_mem_kernel.2 _ (k _ hBaseMem))⟩) hu
  · have sp : ContractibleTraceBalls.DerivationKernelCondition := fun D y h => closure_mono (Set.image_mono fun _ k => k.elim fun _ k => k.2.1) ((special_point_stabilizer_dense a2 h).2 _)
    have := map_mem_closure₂ (f := fun a b : SquareMatrix D.n ℝ => a * b) (u := realMatrix '' {g | padicGL D g}) continuous_mul (ContractibleTraceBalls.involution_mem_closure_rational h sp)
      (ContractibleTraceBalls.involution_mem_closure_rational (exp_ad_mem_hermitianDomain ((-2⁻¹ : ℝ) • Z) h) sp) (by
        rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
        exact ⟨_, auto_mul p q, ratMatrixToReal_mul a b⟩)
    beta_reduce at this
    rwa [(ContractibleTraceBalls.weightAt_smul ((mem_pp_iff_anti_fixed (mem_periods_of_mem_domain h)).1 m) _).exists_lattice_matrix_factorization (mem_periods_of_mem_domain h) rfl, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_neg,
      ← ad_add, ← neg_smul, ← add_smul, show (- -2⁻¹ + - -2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  · have w : ∀ x ∈ D.X, x - D.y₀ ∈ project2 U := fun x m => (e.ge m).2
    refine ⟨sInf_le ⟨t.1.2.1, mem_reduce_of_le h t.1.2.1 (jacobian_det_ne_zero_of_relations h (eventually_mem_nhdsWithin.mono fun x m =>
      sub_sub_sub_cancel_right x c D.y₀ ▸ sub_mem (w x m) (w c h)))⟩, fun S s V v k => ?_⟩
    obtain ⟨O, o, m, le⟩ := mem_nhdsWithin.1 s
    have r : ∀ x ∈ D.X ∩ O, x ∈ project2 V := fun x b => (project2 V).closed_of_finiteDimensional.closure_subset_iff.2
      (fun y q => realSpan_le_realSpan_iff.2 (k y (le ⟨q.1, q.2.2.1⟩) q.2.2) (admissible_minimal_subspace q.2.2.1).2.2)
      (o.inter_closure ⟨b.2, (frameworkInput D).2.2 ⊤ x ⟨b.1, fun _ _ _ _ => trivial, mem_realSpan_top⟩⟩)
    exact (((minLie D U _).2 t).1 c (e.ge h)).2 V v (inf_le_right.trans (jacobian_det_ne_zero_of_relations h (mem_of_superset
      (inter_mem_nhdsWithin _ (o.mem_nhds m)) fun x b => sub_mem (r x b) (r c ⟨h, m⟩))))

end PureShimura2.scaleFactor5.SpecialPointStructure
