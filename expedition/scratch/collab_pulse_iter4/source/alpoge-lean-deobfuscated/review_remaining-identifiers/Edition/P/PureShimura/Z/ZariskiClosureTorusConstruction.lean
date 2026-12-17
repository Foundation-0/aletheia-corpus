/- Reading edition
Builds torus elements from matrices with H³ = H, proves they are automorphisms
multiplicative in z, and shows such elements lie in the polynomial closure of ℓ-adic orbit
sets.
-/

import P.PureShimura.C.CongruenceLimitsAndAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E.Estimates31 PureShimura2.Top.U Module Filter Topology PureShimura2.LinearGroup MvPolynomial
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation
open E (ComplexSubfield absoluteGaloisGroup FormAlgebra toPadicSquareMatrix UniformResiduesBelowDepth)
variable {n : ℕ} {L : LieLattice2 n}
section
variable {K : Type} [Field K] {𝒮 : Set (SquareMatrix n K)} {g g' ε H : SquareMatrix n K} {z : K} {b : Vec2 n K}
def IsInZariskiClosure (𝒮 : Set (SquareMatrix n K)) (g : SquareMatrix n K) : Prop := ∀ Q : MvPolynomial (Fin n × Fin n) K,
  (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
theorem exists_poly_eval_eq_linear (φ : SquareMatrix n K →ₗ[K] K) : ∃ Q : MvPolynomial (Fin n × Fin n) K, ∀ a : SquareMatrix n K, eval (fun i => a i.1 i.2) Q = φ a :=
  ⟨∑ i, ∑ j, X (i, j) * C (φ (single i j 1)), fun a => by
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
theorem IsInZariskiClosure.ratio_scalar_descends (h : IsInZariskiClosure 𝒮 g) {W : Submodule K (SquareMatrix n K)} (e : ∀ a ∈ 𝒮, a ∈ W) : g ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).1 fun φ u => by
    obtain ⟨Q, q⟩ := exists_poly_eval_eq_linear φ
    exact (q g).symm.trans (h Q fun a m => (q a).trans ((Submodule.mem_dualAnnihilator φ).1 u a (e a m)))
theorem IsInZariskiClosure.map (h : IsInZariskiClosure 𝒮 g) (f : SquareMatrix n K →ₗ[K] SquareMatrix n K) (c : SquareMatrix n K) {𝒯 : Set (SquareMatrix n K)} (e : ∀ a ∈ 𝒮, f a + c ∈ 𝒯) :
    IsInZariskiClosure 𝒯 (f g + c) := fun Q u => by
  obtain ⟨Q', q⟩ : ∃ Q' : MvPolynomial (Fin n × Fin n) K, ∀ a : SquareMatrix n K,
      eval (fun i => a i.1 i.2) Q' = eval (fun i => (f a + c) i.1 i.2) Q := by
    clear u
    induction Q using MvPolynomial.induction_on with
    | C t => exact ⟨C t, fun _ => by simp only [eval_C]⟩
    | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', fun x => by rw [map_add, map_add, a, b]⟩
    | mul_X p i a =>
      obtain ⟨p', a⟩ := a
      obtain ⟨r, b⟩ := exists_poly_eval_eq_linear (entryLinearMap K K i.1 i.2 ∘ₗ f)
      exact ⟨p' * (r + C (c i.1 i.2)), fun x => by rw [map_mul, map_mul, map_add, a, b, eval_C, eval_X]; rfl⟩
  exact (q g).symm.trans (h Q' fun a m => (q a).trans (u _ (e a m)))
def cornerExtend (ε g : SquareMatrix n K) : SquareMatrix n K := ε * g + (1 - ε)
theorem cornerExtend_one : cornerExtend ε 1 = 1 := by rw [cornerExtend, mul_one, add_sub_cancel]
theorem cornerExtend_mul (i : ε * ε = ε) (c : g * ε = ε * g) : cornerExtend ε (g * g') = cornerExtend ε g * cornerExtend ε g' := by
  have h : ε * g * ε = ε * g := by rw [mul_assoc, c, ← mul_assoc, i]
  simp only [cornerExtend, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul]
  abel
theorem idem_mul_cornerExtend (i : ε * ε = ε) : ε * cornerExtend ε g = ε * g := by rw [cornerExtend, mul_add, mul_sub, ← mul_assoc, i, mul_one, sub_self, add_zero]
theorem cornerExtend_mul_idem (i : ε * ε = ε) (c : g * ε = ε * g) : cornerExtend ε g * ε = ε * g := by
  rw [cornerExtend, add_mul, sub_mul, mul_assoc, c, ← mul_assoc, i, one_mul, sub_self, add_zero]
theorem cornerExtend_isAut (e : ε ∈ adCentralizer L K) (i : ε * ε = ε) (h : harm L g) : harm L (cornerExtend ε g) := fun x => by
  have a : ∀ y, ε * ad L K y * ε = ε * ad L K y := fun y => by rw [mul_assoc, ← mem_centralizer_iff3.1 e, ← mul_assoc, i]
  rw [cornerExtend, add_mulVec, ← mulVec_mulVec, ad_add, ad_mulVec_of_mem e, ad_mulVec_of_mem (sub_mem (one_mem _) e), add_mul, mul_assoc, h]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, a, mul_one, one_mul, ← mem_centralizer_iff3.1 e]
  abel
theorem ncard_spectrum_le (g : SquareMatrix n K) : (spectrum K g).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := g.charpoly.roots.toFinset) (fun a u => ?_) (Finset.finite_toSet _)).trans ?_
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots g.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 u))
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (by simp))
variable [CharZero K]
def segmentProfile (H : SquareMatrix n K) (z : K) : SquareMatrix n K := 1 + (z - 1) • (2 : K)⁻¹ • (H ^ 2 + H) + (z⁻¹ - 1) • (2 : K)⁻¹ • (H ^ 2 - H)
theorem eigenspaces_top_of_cube_eq (h : H ^ 3 = H) : ⨆ k, LaurentPoly H k = ⊤ := Submodule.eq_top_iff'.2 fun v => by
  have e : ∀ (k : ℤ) (M : SquareMatrix n K), H * M = (k : K) • M → M *ᵥ v ∈ ⨆ k, LaurentPoly H k := fun k M e =>
    Submodule.mem_iSup_of_mem k (mem_eigenspace_iff3.2 (by rw [mulVec_mulVec, e, smul_mulVec]))
  have := add_mem (e 0 (1 - H ^ 2) (by rw [mul_sub, ← pow_succ', h]; simp)) (Submodule.smul_mem _ (2 : K)⁻¹ (add_mem
    (e 1 (H ^ 2 + H) (by rw [mul_add, ← pow_succ', h, ← sq, add_comm]; simp))
    (e (-1) (H ^ 2 - H) (by rw [mul_sub, ← pow_succ', h, ← sq]; simp))))
  rwa [← add_mulVec, ← smul_mulVec, ← add_mulVec, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero, sub_add_cancel,
    one_mulVec] at this
theorem segmentProfile_mulVec_eigen (h : H ^ 3 = H) (z : K) (k : ℤ) : ∀ w ∈ LaurentPoly H k, segmentProfile H z *ᵥ w = z ^ k • w := fun w u => by
  have e := mem_eigenspace_iff3.1 u
  have e2 : H ^ 2 *ᵥ w = ((k : K) * k) • w := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have e3 : ((k * (k - 1) * (k + 1) : ℤ) : K) • w = 0 := by
    have := congrArg (· *ᵥ w) h
    simp only [pow_succ' H 2, ← mulVec_mulVec, e2, mulVec_smul, e, smul_smul] at this
    rw [← sub_eq_zero.2 this, ← sub_smul]
    congr 1
    push_cast
    ring
  rcases smul_eq_zero.1 e3 with e3 | rfl
  · simp only [segmentProfile, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, e2]
    rcases mul_eq_zero.1 (Int.cast_eq_zero.1 e3) with e3 | e3
    · rcases mul_eq_zero.1 e3 with rfl | e3
      · simp
      · rw [sub_eq_zero.1 e3, zpow_one, Int.cast_one]; module
    · rw [eq_neg_of_add_eq_zero_left e3, _root_.zpow_neg_one, Int.cast_neg, Int.cast_one]; module
  · rw [mulVec_zero, smul_zero]
theorem segmentProfile_mul_inv (h : H ^ 3 = H) (z0 : z ≠ 0) : segmentProfile H z * segmentProfile H z⁻¹ = 1 := matrix_ext_of_eigenspaces_top (eigenspaces_top_of_cube_eq h) fun k w u => by
  rw [← mulVec_mulVec, segmentProfile_mulVec_eigen h _ k w u, mulVec_smul, segmentProfile_mulVec_eigen h _ k w u, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z0,
    _root_.one_zpow, one_smul, one_mulVec]
theorem hasHomogeneousRepresentation_segmentProfile (h : ad L K b ^ 3 = ad L K b) (z0 : z ≠ 0) : harm L (segmentProfile (ad L K b) z) := by
  obtain ⟨s, a, e⟩ := exists_aut_scaling_eigenspaces (eigenspaces_top_of_cube_eq h) z0
  rwa [matrix_ext_of_eigenspaces_top (eigenspaces_top_of_cube_eq h) fun k w u => (segmentProfile_mulVec_eigen h z k w u).trans (e k w u).symm]
omit [CharZero K] in
theorem segmentProfile_commute (c : Commute H g) : segmentProfile H z * g = g * segmentProfile H z :=
  ((Commute.one_left g).add_left ((((c.pow_left 2).add_left c).smul_left _).smul_left _)).add_left
    ((((c.pow_left 2).sub_left c).smul_left _).smul_left _)
omit [CharZero K] in
theorem cornerExtend_segmentProfile (i : ε * ε = ε) (c : ε * H = H * ε) : cornerExtend ε (segmentProfile H z) = segmentProfile (ε * H) z := by
  rw [segmentProfile, segmentProfile, cornerExtend, Commute.mul_pow c, sq ε, i]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  abel
omit [CharZero K] in
theorem conj_segmentProfile (i : g * g' = 1) : g * segmentProfile H z * g' = segmentProfile (g * H * g') z := by
  rw [segmentProfile, segmentProfile, conj_pow3 i (mul_eq_one_comm.1 i)]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, i]
omit [CharZero K] in
theorem segmentProfile_map {K' : Type} [Field K'] (f : K →+* K') : (segmentProfile H z).map f = segmentProfile (H.map f) (f z) := Matrix.ext fun i j => by
  simp [segmentProfile, one_apply, sq, mul_apply, apply_ite f, map_ofNat]
theorem span_mem_of_forall {s : Set (Vec2 n ℚ)} {V : centralizerSet n K} (e : ∀ v ∈ s, padicVal K v ∈ V) : ∀ v ∈ Submodule.span ℚ s, padicVal K v ∈ V :=
  (Submodule.span_le (p := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 e
theorem mem_of_basis_mem2 {V : centralizerSet n K} (e : ∀ v, padicVal K v ∈ V) (y : Vec2 n K) : y ∈ V := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => V.smul_mem _ (ratVecCast_single_one (R := K) i ▸ e _)
omit [CharZero K] in
theorem pieceRange (U : centralizerSet n K) : ∃ A : SquareMatrix n K, (∀ a, A *ᵥ a ∈ U) ∧ ∀ a ∈ U, A *ᵥ a = a := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have q := LinearMap.toMatrix'_mulVec (U.subtype ∘ₗ f)
  exact ⟨_, fun a => q a ▸ (f a).2, fun a u => (q a).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))⟩
variable (L) in
def gatherAt (A : SquareMatrix n K) : centralizerSet n K where
  carrier := {v | ∃ f : SquareMatrix n K →ₗ[K] Vec2 n K, ∀ g, (∀ X ∈ adCentralizer L K, g * X = X * g) → f (g * A) = g *ᵥ v}
  add_mem' := fun ⟨f, a⟩ ⟨f', b⟩ => ⟨f + f', fun g c => by rw [LinearMap.add_apply, a g c, b g c, mulVec_add]⟩
  zero_mem' := ⟨0, fun g _ => (mulVec_zero g).symm⟩
  smul_mem' := fun t _ ⟨f, a⟩ => ⟨t • f, fun g c => by rw [LinearMap.smul_apply, a g c, mulVec_smul]⟩
omit [CharZero K] in
theorem mul_mulVec_mem_orbitSpan {A X : SquareMatrix n K} (c : X ∈ adCentralizer L K) (v : Vec2 n K) : X *ᵥ A *ᵥ v ∈ gatherAt L A :=
  ⟨X.mulVecLin ∘ₗ (mulVecBilin K K).flip v, fun g e => show X *ᵥ (g * A) *ᵥ v = _ by
    rw [← mulVec_mulVec, mulVec_mulVec, ← e X c, ← mulVec_mulVec]⟩
end
theorem tendsto_segmentProfile_difference {K : Type} [NormedField K] [CharZero K] (H : SquareMatrix n K) {t : ℕ → K} (z : ∀ j, t j ≠ 0 ∧ 1 + t j ≠ 0)
    (h : Tendsto t atTop (𝓝 0)) : Tendsto (fun j => (t j)⁻¹ • (segmentProfile H (1 + t j) - 1)) atTop (𝓝 H) := by
  have := ((((h.const_add 1).inv₀ (by simp)).neg.smul_const ((2 : K)⁻¹ • (H ^ 2 - H))).const_add ((2 : K)⁻¹ • (H ^ 2 + H))).congr
    (f₂ := fun j => (t j)⁻¹ • (segmentProfile H (1 + t j) - 1)) fun j => by
      have := (z j).1
      have := (z j).2
      rw [segmentProfile]
      match_scalars <;> field_simp <;> ring
  rwa [show (2 : K)⁻¹ • (H ^ 2 + H) + -(1 + 0 : K)⁻¹ • (2 : K)⁻¹ • (H ^ 2 - H) = H by rw [add_zero, inv_one]; module] at this

variable {l : ℕ} [Fact l.Prime] {D : Datum2} {y : Vec2 D.n ℝ} {k : ComplexSubfield} {S : Scheme2}
theorem continuous5 : Continuous (padicAlgebraMap l) := continuous_algebraMap _ _
theorem hTLeL (j : ℕ) : padicAlgebraMap l (l ^ (j + 1)) ≠ 0 ∧ 1 + padicAlgebraMap l (l ^ (j + 1)) ≠ 0 :=
  ⟨(map_ne_zero _).2 (pow_ne_zero _ relativeMass), by
    have : ((1 + l ^ (j + 1) : ℕ) : isPrimrecApproximation l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this⟩
theorem tendsto_prime_pow_image_zero : Tendsto (fun j : ℕ => padicAlgebraMap l (l ^ (j + 1))) atTop (𝓝 0) :=
  map_zero (padicAlgebraMap l) ▸ (continuous5.tendsto 0).comp (tendsto_pow_prime_zero.comp (tendsto_add_atTop_nat 1))
omit [Fact l.Prime] in
theorem prod_unipotent_mem {s : ℕ} {Z : Fin s → Vec2 D.n ℂ} (h : ∀ i, ad D.L ℂ (Z i) ^ 3 = 0) {P : Submonoid (SquareMatrix D.n ℂ)}
    (e : ∀ i, Lie.isAutomorphismMatrix D.L (D.e2 (Z i)) → D.e2 (Z i) ∈ P) : (List.ofFn fun i => D.e2 (Z i)).prod ∈ P :=
  P.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => e i ⟨.of_mul_eq_one _ (truncExp_mul_truncExp_neg (h i)), isAut_exp_of_ad_cube_zero (h i)⟩)
def autSubmonoid {K : Type} [Field K] (L : LieLattice2 n) : Submonoid (SquareMatrix n K) :=
  ⟨⟨{g | Lie.isAutomorphismMatrix L g}, fun a b => ⟨a.1.mul b.1, harm.mul a.2 b.2⟩⟩, isUnit_one, fun x => by rw [one_mul, mul_one, one_mulVec]⟩
theorem hStrictAtK (ht : SourceHypotheses.UnipotentClosureVanishing S) (h : (S.C D).Support2 k y) (σ : ℂ ≃+* isPrimrecApproximation l) : ∃ (s : ℕ) (Z : Fin s → Vec2 D.n ℂ) (b : Vec2 D.n (isPrimrecApproximation l)),
    (∀ i, Z i ∈ Submodule.span ℂ (permutationTags '' (project2 (D.partner y) : Set (Vec2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
    b = σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • permutationTags y)) ∧ ad D.L _ b ^ 3 = ad D.L _ b ∧
    ∀ A : SquareMatrix D.n ℚ, (∀ a, A *ᵥ a ∈ D.shiftDerivation (D.partner y)) → ∀ z ≠ 0,
      IsInZariskiClosure {X | ∃ g ∈ hImageMem4 l (S.C D) k y, X = g.map (padicAlgebraMap l) * hqMem3 _ A} (segmentProfile (ad D.L _ b) z * hqMem3 _ A) := by
  obtain ⟨φ, f⟩ := E.CompletionExtension.exists_frobenius_lift3 l
  obtain ⟨s, Z, g, hGCondition, e, H⟩ := ht D y k h l ⟨(NormedField.toAbsoluteValue _).comp (f := σ.toRingHom) σ.injective,
    σ.trans (φ.toRingEquiv.trans σ.symm), fun a b => (congrArg norm (map_add σ a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ⟨Fact.out, (congrArg norm ((map_natCast σ l).trans (map_natCast (padicAlgebraMap l) l).symm)).trans ((norm_algebraMap' _ _).trans Padic.norm_p)⟩,
    fun a => ⟨(congrArg norm (σ.apply_symm_apply _)).trans (E.CompletionExtension.norm_galois_apply_eq l φ _), fun u => show ‖σ (σ.symm (φ (σ a)) - a ^ l)‖ < 1 by
      rw [map_sub, map_pow, σ.apply_symm_apply]; exact f _ u⟩⟩
  have hGLie : Lie.isAutomorphismMatrix D.L g := e ▸ prod_unipotent_mem (P := autSubmonoid D.L) (fun i => (hGCondition i).2) fun _ a => a
  obtain ⟨i, i', -⟩ := isAutomorphismMatrix_inv hGLie
  have e1 : ad D.L _ (σ ∘ (g *ᵥ (-I • permutationTags y))) = (g * (-I • D.complexAdjoint y) * g⁻¹).map σ := by
    rw [Datum2.complexAdjoint, ← ad_smul, ← harm.ad_mulVec_eq_conj hGLie.2 i]
    exact (ad_map_ringHom σ.toRingHom _).symm
  have q : ∀ (x : Fin D.n × Fin D.n → ℂ) (Q : MvPolynomial _ (isPrimrecApproximation l)), σ (eval x (map σ.symm.toRingHom Q)) = eval (σ ∘ x) Q :=
    fun x Q => by induction Q using MvPolynomial.induction_on <;> simp_all
  refine ⟨s, Z, _, hGCondition, rfl, ?_, fun A hA z z0 Q hQ => ?_⟩
  · rw [← e, e1]
    refine (map_pow σ.toRingHom.mapMatrix _ 3).symm.trans (congrArg σ.toRingHom.mapMatrix ?_)
    rw [conj_pow3 i i', smul_pow, Datum2.complexAdjoint, ad_complex_cube (connectedComponentIn_subset _ _ h.1), neg_pow, I_pow_three]
    simp [show (-1 : ℂ) ^ 3 = -1 by norm_num]
  · have := congrArg σ (H A (map σ.symm.toRingHom Q) hA (fun τ u a m => by
      obtain ⟨g, t⟩ := exists_padic_limit_of_galois_action (l := l) m
      have := (((continuous_eval Q).comp (continuous_pi fun i : Fin D.n × Fin D.n => ((continuous_id.matrix_map continuous5).matrix_mul
        (continuous_const (y := hqMem3 (isPrimrecApproximation l) A))).matrix_elem i.1 i.2)).norm.tendsto g).comp t
      simp only [Function.comp_apply, id, hQ _ ⟨g, ⟨u, ⟨τ, a, m⟩, t⟩, rfl⟩, norm_zero] at this
      refine this.congr fun j => congrArg norm (Eq.trans ?_ (q _ Q).symm)
      exact congrArg (eval · Q) (funext fun i => by simp [mul_apply, hqMem3, Transfer4.queryKey])) (σ.symm z) ((map_ne_zero _).2 z0))
    rw [q, map_zero, show 1 + (σ.symm z - 1) • D.bracket2 y + ((σ.symm z)⁻¹ - 1) • D.pm y = segmentProfile (-I • D.complexAdjoint y) (σ.symm z) by
      rw [segmentProfile, Datum2.bracket2, Datum2.pm, smul_pow, neg_sq, I_sq]; module, conj_segmentProfile i] at this
    rw [← e, e1, ← σ.apply_symm_apply z, ← map_ratCastMatrix σ.toRingHom, ← show _ = segmentProfile (Matrix.map _ σ) (σ _) from segmentProfile_map σ.toRingHom,
      ← Matrix.map_mul]
    exact this
end PureShimura2.E7
