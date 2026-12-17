/- Reading edition
Combines normalized logarithmic derivations, lifts to algebraic closures and bounded
polynomial evaluations to construct a family controlling derivation corrections while
preserving row independence.
-/

module
public import P.Vojta.L.LogDerivativeCorrectionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Fintype (card)
open ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)

private def logDerivMatrix2 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (t k) / t k

private def normalizedLogDerivation {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (i : Fin r) : Derivation ℚ K K :=
  ∑ b, (logDerivMatrix2 v t)⁻¹ i b • v b

private theorem derivation_sum_apply4 {K ι : Type} [Field K] [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (g : K) : (∑ b ∈ s, D b) g = ∑ b ∈ s, D b g := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) D s) g
  simp only [Derivation.coeFnAddMonoidHom_apply] at this
  rw [this, Finset.sum_apply]

private theorem coord_ne_zero_of_log_jacobian_ne_zero2 {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : logJacobianDet v t ≠ 0) (k : Fin r) : t k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem normalized_log_derivation_apply {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : logJacobianDet v t ≠ 0) (i k : Fin r) :
    normalizedLogDerivation v t i (t k) = if i = k then t k else 0 := by
  have hDetUnit : IsUnit (logDerivMatrix2 v t).det := isUnit_iff_ne_zero.mpr h
  have hm := congrFun (congrFun (Matrix.nonsing_inv_mul _ hDetUnit) i) k
  have hk := coord_ne_zero_of_log_jacobian_ne_zero2 v t h k
  have : normalizedLogDerivation v t i (t k) = ((logDerivMatrix2 v t)⁻¹ * logDerivMatrix2 v t) i k * t k := by
    rw [normalizedLogDerivation, derivation_sum_apply4, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [logDerivMatrix2, mul_assoc, div_mul_cancel₀ _ hk]
  rw [this, hm, Matrix.one_apply]
  split_ifs <;> simp

private theorem normalized_log_derivation_eq_zero {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (g : K) (hg : ∀ i, v i g = 0) (i : Fin r) : normalizedLogDerivation v t i g = 0 := by
  rw [normalizedLogDerivation, derivation_sum_apply4]
  simp [hg]

private theorem subst_comp_algebra_map {K Ω π κ : Type} [Field K] [Field Ω] [Algebra K Ω] (p : π → K)
    (G : MvPolynomial (π ⊕ κ) ℤ) :
    subst (algebraMap K Ω ∘ p) G = MvPolynomial.map (algebraMap K Ω) (subst p G) := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP]; rcases i with i | i <;> simp

private theorem bounded_relations_algebra_map {K Ω γ κ ι : Type} [Field K] [Field Ω] [Algebra K Ω] (a : ℕ)
    (y : γ → K) (t : κ → K) (ξ : ι → K) (h : BoundedAlgebraicRelation a y t ξ) :
    BoundedAlgebraicRelation a (algebraMap K Ω ∘ y) (algebraMap K Ω ∘ t) (algebraMap K Ω ∘ ξ) := by
  intro l
  obtain ⟨G, hb, hNonzero, h0⟩ := h l
  refine ⟨G, hb, ?_, ?_⟩
  · rw [subst_comp_algebra_map]
    exact fun h' => hNonzero ((MvPolynomial.map_injective _ (algebraMap K Ω).injective)
      (by simpa using h'))
  · have : (Sum.elim (algebraMap K Ω ∘ y) fun o : Option κ => o.elim ((algebraMap K Ω ∘ ξ) l)
        (algebraMap K Ω ∘ t)) = algebraMap K Ω ∘ Sum.elim y fun o : Option κ => o.elim (ξ l) t := by
      funext x
      rcases x with x | _ | x <;> rfl
    rw [this, MvPolynomial.aeval_algebraMap_apply, h0, map_zero]

private theorem exists_lifted_derivation_tests (hDerivTests : MultiVarElimApproxStatement) (hlift : TensorValuationExtension.DerivationStatement)
    {K γ ι : Type} [Field K] [CharZero K] [Fintype ι] (r a : ℕ) (y : γ → K) (ξ : ι → K)
    (I : Fin r → ι) (v : Fin r → Derivation ℚ K K) (hι : card ι ≤ a) (hy : ∀ i k, v i (y k) = 0)
    (hDetNeZero20 : logJacobianDet v (ξ ∘ I) ≠ 0) (halg : BoundedAlgebraicRelation a y (ξ ∘ I) ξ) :
    ∃ (S : Finset (MvPolynomial γ ℤ))
      (v' : Fin r → Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
      S.card ≤ elimSizeBound r a ∧ (∀ s ∈ S, Bounded2 (elimSizeBound r a) s) ∧
      (∀ i g, v' i (algebraMap K (AlgebraicClosure K) g) =
        algebraMap K (AlgebraicClosure K) (normalizedLogDerivation v (ξ ∘ I) i g)) ∧
      ∀ (O : ValuationSubring (AlgebraicClosure K)) (𝒲 : ValuationCharData O (elimSizeBound r a))
        (D : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
        (∀ P, Bounded2 (elimSizeBound r a) P →
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P = 0 ∨
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P ∈ 𝒲.H) →
        (∀ s ∈ S, 𝒲.ControlledApprox D (MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ y) s)) →
        ∃ c : Fin r → AlgebraicClosure K, ∀ l,
          𝒲.ControlledApprox (D + ∑ i, c i • v' i) (algebraMap K (AlgebraicClosure K) (ξ l)) := by
  choose v' hv' using fun i => hlift K (normalizedLogDerivation v (ξ ∘ I) i)
  have hVanishIff : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I) k) = 0 ↔ i ≠ k := by
    intro i k
    simp only [Function.comp_apply, hv']
    have := normalized_log_derivation_apply v (ξ ∘ I) hDetNeZero20 i k
    simp only [Function.comp_apply] at this
    rw [this]
    have hk := coord_ne_zero_of_log_jacobian_ne_zero2 v (ξ ∘ I) hDetNeZero20 k
    simp only [Function.comp_apply] at hk
    split_ifs with h <;> simp [h, hk]
  have hVanish : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ y) k) = 0 := by
    intro i k
    simp only [Function.comp_apply, hv', normalized_log_derivation_eq_zero v (ξ ∘ I) (y k) (fun b => hy b k),
      map_zero]
  obtain ⟨S, hcard, hb, hS⟩ := hDerivTests (AlgebraicClosure K) γ ι r a
    (algebraMap K (AlgebraicClosure K) ∘ y) (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)
    (algebraMap K (AlgebraicClosure K) ∘ ξ) v' hι hVanishIff hVanish
    (bounded_relations_algebra_map a y (ξ ∘ I) ξ halg)
  exact ⟨S, v', hcard, hb, hv', fun O 𝒲 D h1 h2 => hS O 𝒲 D h1 h2⟩

private theorem sum_natAbs_coeff_add_le2 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs ≤
      ∑ e ∈ P.support, (P.coeff e).natAbs + ∑ e ∈ Q.support, (Q.coeff e).natAbs := by
  classical
  calc ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs
      ≤ ∑ e ∈ P.support ∪ Q.support, ((P + Q).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ e ∈ P.support ∪ Q.support, ((P.coeff e).natAbs + (Q.coeff e).natAbs) :=
        Finset.sum_le_sum fun e _ => by
          have : (P + Q).coeff e = P.coeff e + Q.coeff e := by simp
          rw [this]
          exact Int.natAbs_add_le _ _
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm

private theorem bounded_X_add_int {σ : Type} (g : ℕ) (hg : 1 ≤ g) (k : σ) (m : ℤ)
    (hm : m.natAbs ≤ 1) :
    Bounded2 g (MvPolynomial.X k + MvPolynomial.C m) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans ?_, (sum_natAbs_coeff_add_le2 _ _).trans ?_⟩
  · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simpa using hg
  · have h1 : ∑ e ∈ (MvPolynomial.X k : MvPolynomial σ ℤ).support,
        ((MvPolynomial.X k : MvPolynomial σ ℤ).coeff e).natAbs = 1 := by
      simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
    have h2 : ∑ e ∈ (MvPolynomial.C m : MvPolynomial σ ℤ).support,
        ((MvPolynomial.C m : MvPolynomial σ ℤ).coeff e).natAbs ≤ 1 := by
      rcases eq_or_ne m 0 with h | h
      · simp [h]
      · rw [MvPolynomial.support_C, ite_eq_right_of_eq_false _ _ (eq_false h), Finset.sum_singleton,
          MvPolynomial.coeff_zero_C]
        exact hm
    have h3 : 2 ≤ 2 ^ g := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    omega

private theorem val_add_int_cast {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {f : K}
    (hf : f ∈ z.A) (m : ℤ) : z.val (f + m) = z.val f + m := by
  have hfm : f + m ∈ z.A := add_mem hf (intCast_mem z.A m)
  unfold RationalPoint2.val
  rw [dite_eq_left hfm, dite_eq_left hf]
  have : (⟨f + m, hfm⟩ : z.A) = ⟨f, hf⟩ + (m : z.A) := by ext; simp
  rw [this, map_add, map_intCast]

private theorem small_of_bounded {σ : Type} {g b X : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hgb : g ≤ b) (hX : 2 ≤ X) : ArithmeticCore.UniformSelection.PolyNorms.Small2 X b P := by
  refine ⟨hP.1.trans hgb, ?_⟩
  calc ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 P ≤ 2 ^ g := hP.2
    _ ≤ X ^ g := Nat.pow_le_pow_left hX g
    _ ≤ X ^ b := Nat.pow_le_pow_right (by omega) hgb

private theorem exists_independent_test_family {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (hreg : GermBasicProperties)
    {γ β : Type} [Fintype γ] [Finite β] (a' X L g : ℕ) (y : γ → 𝒢.K)
    (u : β → Derivation ℚ 𝒢.K 𝒢.K) (S : Finset (MvPolynomial γ ℤ)) (hg : 1 ≤ g) (hGLeSize : g ≤ size L)
    (hGammaStep : card γ ≤ g) (hCardLePow : card γ ≤ 2 ^ a') (hs : 𝒢.s ≤ a') (ha : a' ≤ L) (hX : 2 ≤ X)
    (hS : S.card ≤ g) (hBoundedS : ∀ s ∈ S, Bounded2 g s)
    (hy : ∀ k, 𝒢.weightedSimplex X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c)
    (hValEq14 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0)
    (hli : LinearIndependent F (𝒢.derivationEvalMatrix u y).row) :
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), (∀ l, Bounded2 g (τ l)) ∧
      𝒢.NonexceptionalSUnitValuationBound (2 * g) X (L + endpointCutWeight a' 1) (fun l => MvPolynomial.aeval y (τ l)) ∧
      LinearIndependent F (𝒢.derivationEvalMatrix u fun l => MvPolynomial.aeval y (τ l)).row ∧
      (∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → ∃ l, τ l = s) ∧
      ∀ k, ∃ l, ∃ m : ℤ, MvPolynomial.aeval y (τ l) = y k + m := by
  classical
  let m : γ → ℤ := fun k => if 𝒢.z.val (y k) = 0 then 1 else 0
  let T : Finset (MvPolynomial γ ℤ) := S.filter (fun s => MvPolynomial.aeval y s ≠ 0) ∪
    Finset.univ.image fun k => MvPolynomial.X k + MvPolynomial.C (m k)
  have hshift : ∀ k, MvPolynomial.X k + MvPolynomial.C (m k) ∈ T := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hT : ∀ P ∈ T, Bounded2 g P ∧ 𝒢.z.val (MvPolynomial.aeval y P) ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨hMem, hNonzero⟩ := Finset.mem_filter.mp h
      exact ⟨hBoundedS P hMem, hValEq14 P hMem hNonzero⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      refine ⟨bounded_X_add_int g hg k (m k) (by simp only [m]; split_ifs <;> simp), ?_⟩
      rw [show MvPolynomial.aeval y (MvPolynomial.X k + MvPolynomial.C (m k)) = y k + (m k : 𝒢.K) by
        simp, val_add_int_cast 𝒢.z (hy k).1.1 (m k)]
      simp only [m]
      split_ifs with h0
      · simp [h0]
      · simpa using h0
  have hmem : ∀ l, (T.equivFin.symm l : MvPolynomial γ ℤ) ∈ T := fun l => (T.equivFin.symm l).2
  refine ⟨T.card, fun l => (T.equivFin.symm l : MvPolynomial γ ℤ), fun l => (hT _ (hmem l)).1,
    ⟨?_, fun l => ⟨?_, (hT _ (hmem l)).2⟩⟩, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, two_mul]
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_filter_le _ _).trans hS)
      (Finset.card_image_le.trans ?_))
    simpa using hGammaStep
  · exact (hreg F 𝒢 a' X L).2.2.2.1 γ y _ hs ha hX hCardLePow (fun k => (hy k).1)
      (small_of_bounded (hT _ (hmem l)).1 hGLeSize hX)
  · cases nonempty_fintype β
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine (Fintype.linearIndependent_iff.mp hli) c ?_
    funext k
    have h := congrFun hc (T.equivFin ⟨_, hshift k⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h ⊢
    simpa [Germ.derivationEvalMatrix, Matrix.row, map_intCast] using h
  · intro s hs hNonzero
    exact ⟨T.equivFin ⟨s, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hNonzero⟩)⟩, by simp⟩
  · intro k
    exact ⟨T.equivFin ⟨_, hshift k⟩, m k, by simp⟩

private theorem small_mono_right2 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ}
    (h : ArithmeticCore.UniformSelection.PolyNorms.Small2 X b P) (hb : b ≤ b') (hX : 1 ≤ X) : ArithmeticCore.UniformSelection.PolyNorms.Small2 X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem size_mono2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem le_size2 (L : ℕ) : L ≤ size L :=
  ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self)).le

private theorem weight_one_add_zero_le_six (a : ℕ) : endpointCutWeight a 1 + endpointCutWeight a 0 ≤ endpointCutWeight a 6 := by
  unfold endpointCutWeight
  have hx : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = x at hx ⊢
  have h5 : 2 ≤ x ^ 5 := hx.trans (Nat.le_self_pow (by norm_num) _)
  calc x ^ 1 + x ^ 0 = x + 1 := by rw [pow_one, pow_zero]
    _ ≤ x * 2 := by omega
    _ ≤ x * x ^ 5 := Nat.mul_le_mul_left _ h5
    _ = x ^ 6 := by ring

private theorem locallyRealizable_shift_zero {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.Admissible4 a X L 6) :
    𝒢.Admissible4 a X (L + endpointCutWeight a 1) 0 := by
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hHMem => h.2.2.2 H hH ?_⟩
  refine small_mono_right2 hHMem (size_mono2 ?_) (by have := h.2.2.1; omega)
  have := weight_one_add_zero_le_six a
  omega

private theorem le_towerBound (r a : ℕ) : a ≤ elimSizeBound r a := by
  unfold elimSizeBound
  refine (Nat.lt_pow_succ_log_self (by norm_num) a).le.trans (Nat.pow_le_pow_right two_pos ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem controlled_approx_congr {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}
    (𝒲 : ValuationCharData O n) {D D' : Derivation ℚ Ω Ω} {x : Ω} (h : D x = D' x) (hD : 𝒲.ControlledApprox D x) :
    𝒲.ControlledApprox D' x := by
  unfold ValuationCharData.ControlledApprox at hD ⊢
  rwa [← h]

private theorem aeval_algebraic_closure_map {K σ : Type} [Field K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ x) P =
      algebraMap K (AlgebraicClosure K) (MvPolynomial.aeval x P) :=
  MvPolynomial.aeval_algebraMap_apply _ _ _

theorem construct_controlled_test_family : TestFamilyFromDerivationLifts := by
  intro hlift hreg _ _ hDerivTests F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u hUAux
  obtain ⟨hsq, -, hEltSpec, hξ, -, hγ, hy, -, hvy, hDetNeZero20, hli, halg⟩ := hUAux
  have hALeBound : a ≤ elimSizeBound r a := le_towerBound r a
  have hg1 : 1 ≤ elimSizeBound r a := Nat.one_le_two_pow
  have hgg : elimSizeBound r a ≤ a' := (Nat.le_self_pow two_ne_zero _).trans hsq
  have hStageAux := locallyRealizable_shift_zero 𝒢 hEltSpec
  obtain ⟨hs, hSizeLe, hX, -⟩ := hEltSpec
  have hGLeSize : elimSizeBound r a ≤ size L := hgg.trans (hSizeLe.trans (le_size2 L))
  have hCardLePow : card γ ≤ 2 ^ a' := (hγ.trans (hALeBound.trans hgg)).trans Nat.lt_two_pow_self.le
  obtain ⟨S, v₀, hS, hBoundedS, hv₀, hLiftSpec10⟩ :=
    exists_lifted_derivation_tests hDerivTests hlift r a y ξ I v hξ.1 hvy hDetNeZero20 halg
  have hValEq14 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0 := by
    intro s hs' hNonzero
    have hEvalSimplex : 𝒢.weightedSimplex X (L + endpointCutWeight a' 1) (MvPolynomial.aeval y s) :=
      (hreg F 𝒢 a' X L).2.2.2.1 γ y s hs hSizeLe hX hCardLePow (fun k => (hy k).1)
        (small_of_bounded (hBoundedS s hs') hGLeSize hX)
    exact ((hreg F 𝒢 a' X (L + endpointCutWeight a' 1)).2.2.2.2.1 _ hStageAux hEvalSimplex).1 hNonzero
  obtain ⟨N, τ, hRatioLe, hUnitAux, hLinIndep, hSumBound, -⟩ := exists_independent_test_family 𝒢 hreg a' X L (elimSizeBound r a) y u S
    hg1 hGLeSize (hγ.trans hALeBound) hCardLePow hs hSizeLe hX hS hBoundedS hy hValEq14 hli
  refine ⟨N, τ, hRatioLe, hUnitAux, hLinIndep, ?_⟩
  intro v' hv' O 𝒲 D hH hHAux
  have helim : (Sum.elim (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ y)
      (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ ξ ∘ I)) =
      algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ Sum.elim y (ξ ∘ I) := by
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨c, hc⟩ := hLiftSpec10 O 𝒲 D (fun P hP => by rw [helim, aeval_algebraic_closure_map]; exact hH P hP)
    (fun s hs' => by
      rw [aeval_algebraic_closure_map]
      by_cases h0 : MvPolynomial.aeval y s = 0
      · left
        rw [h0, map_zero]
      · obtain ⟨l, hl⟩ := hSumBound s hs' h0
        rw [← hl]
        exact hHAux l)
  refine ⟨fun b => ∑ i, c i * algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ((logDerivMatrix2 v (ξ ∘ I))⁻¹ i b),
    fun l => controlled_approx_congr 𝒲 ?_ (hc l)⟩
  simp only [Derivation.add_apply, derivation_sum_apply4, Derivation.smul_apply, smul_eq_mul, hv₀,
    hv', normalizedLogDerivation, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end ArithmeticCore.V.AtlasAssembly
