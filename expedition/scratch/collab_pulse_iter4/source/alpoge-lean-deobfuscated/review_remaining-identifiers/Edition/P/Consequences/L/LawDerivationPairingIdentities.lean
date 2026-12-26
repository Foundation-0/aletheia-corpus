/- Reading edition
On the diagonal, use vanishing at base points to show proportionality of the
difference law coordinates to those of the identity. Relate the resulting pairing
to the logarithmic form and prove the cross-multiplied identity for two laws.
-/

module
public import P.Consequences.B.BihomogeneousLawPolynomials
public import P.Consequences.C.CompositumSpecialisationDifferences
public import P.Consequences.D.DerivationExtensionAndCompatibleSteps
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AdditionLawIdentities
open MvPolynomial TensorProduct

variable (S : ProductCompatibility) {m n : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
  {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
  {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

section Transfer

private theorem aeval_smul_of_homogeneous {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

private theorem aeval_eq_zero_of_vanishes_on_base_points {q : MvPolynomial (Fin (S.r + 1)) S.E}
    (hq : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) :=
    Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : X o * q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have hAevalZero : ∀ i, aeval y (σ i) = 0 := fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [map_mul, hq y hy0 hAevalZero, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have hILeKer : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx i
  have h := hILeKer hN
  rw [RingHom.mem_ker] at h
  erw [map_pow, map_mul, aeval_X] at h
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp h).1).resolve_left ho

private theorem aeval_sum_elim_expand {A B : Type} [Fintype A] [Fintype B] {T : Type} [CommRing T] [Algebra S.E T]
    (F : MvPolynomial (A ⊕ B) S.E) (v : A → T) (w : B → T) :
    aeval (Sum.elim v w) F =
      ∑ γ ∈ F.support, (∏ a, v a ^ γ (Sum.inl a)) * (F.coeff γ • ∏ b, w b ^ γ (Sum.inr b)) := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Algebra.smul_def]
  ring

private theorem tensor_aeval_eq_zero {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (hy0 : y ≠ 0)
    (hy : ∀ i, aeval y (σ i) = 0) :
    aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] y l) F = 0 := by
  classical
  let weightedMonomial : F.support → L := fun γ => F.coeff γ.1 • ∏ b, y b ^ γ.1 (Sum.inr b)
  let W : Submodule S.E L := Submodule.span S.E (Set.range weightedMonomial)
  have hMonomMem : ∀ γ, weightedMonomial γ ∈ W := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have : Module.Finite S.E W := Module.Finite.span_of_finite S.E (Set.finite_range _)
  let basisW := Module.finBasis S.E W
  let lam : F.support → Fin (Module.finrank S.E W) → S.E := fun γ u => basisW.repr ⟨weightedMonomial γ, hMonomMem γ⟩ u
  have hrep : ∀ γ, weightedMonomial γ = ∑ u, lam γ u • (basisW u : L) := fun γ => by
    have := congrArg Subtype.val (basisW.sum_repr ⟨weightedMonomial γ, hMonomMem γ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let H : Fin (Module.finrank S.E W) → MvPolynomial (Fin (S.r + 1)) S.E := fun u =>
    ∑ γ : F.support, C (lam γ u) * ∏ a, X a ^ γ.1 (Sum.inl a)
  have hH : ∀ u, aeval x (H u) = 0 := by
    intro u
    refine aeval_eq_zero_of_vanishes_on_base_points S ?_ hx0 hx
    intro a ha0 ha
    have hFa : aeval (Sum.elim (fun l => algebraMap S.E L (a l)) y) F = 0 := by
      have hq : ∀ b : Fin (S.r + 1) → S.E, b ≠ 0 → (∀ i, aeval b (σ i) = 0) →
          aeval b (aeval (Sum.elim (fun l => C (a l)) X) F) = 0 := by
        intro b hbMem32 hb
        rw [← AlgHom.comp_apply, comp_aeval]
        have hFunEq11 : (fun s => aeval b (Sum.elim (fun l => C (a l)) X s)) = Sum.elim a b := by
          funext s
          cases s <;> simp
        rw [hFunEq11]
        exact hF a b ha0 hbMem32 ha hb
      have := aeval_eq_zero_of_vanishes_on_base_points S hq hy0 hy
      rw [← AlgHom.comp_apply, comp_aeval] at this
      have hFunEq11 : (fun s => aeval y (Sum.elim (fun l => C (a l)) X s)) =
          Sum.elim (fun l => algebraMap S.E L (a l)) y := by
        funext s
        cases s <;> simp
      rw [hFunEq11] at this
      exact this
    rw [aeval_sum_elim_expand] at hFa
    have hsum : (∑ γ : F.support, (∏ l, a l ^ γ.1 (Sum.inl l)) • (⟨weightedMonomial γ, hMonomMem γ⟩ : W)) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hFa, ← Finset.sum_coe_sort F.support]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Submodule.coe_smul, Algebra.smul_def, map_prod, map_pow, weightedMonomial]
    have := congrArg (fun w => basisW.repr w u) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, lam]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [aeval_sum_elim_expand, ← Finset.sum_coe_sort F.support]
  have hProdEq : ∀ γ : F.support, (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) *
      (F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b)) =
      ∑ u, (lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (basisW u : L) := by
    intro γ
    have h1 : (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) =
        (∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (1 : L) := by
      have := map_prod (Algebra.TensorProduct.includeLeft : L →ₐ[S.E] L ⊗[S.E] L)
        (fun a => x a ^ γ.1 (Sum.inl a)) Finset.univ
      simp only [Algebra.TensorProduct.includeLeft_apply, map_pow] at this
      exact this.symm
    have h2 : F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b) = (1 : L) ⊗ₜ[S.E] weightedMonomial γ := by
      have := map_prod (Algebra.TensorProduct.includeRight : L →ₐ[S.E] L ⊗[S.E] L)
        (fun b => y b ^ γ.1 (Sum.inr b)) Finset.univ
      simp only [Algebra.TensorProduct.includeRight_apply, map_pow] at this
      rw [← this, ← tmul_smul]
    rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hrep, tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tmul_smul, smul_tmul']
  simp only [hProdEq]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← sum_tmul]
  have := hH u
  simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X] at this
  have h0 : ∑ γ : F.support, lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a) = 0 := by
    rw [← this]
    exact Finset.sum_congr rfl fun γ _ => by rw [Algebra.smul_def]
  rw [h0, zero_tmul]

private theorem productMap_aeval_tensor {K2 : Type} [Field K2] [Algebra S.E K2] (i i' : L →ₐ[S.E] K2) {A B : Type}
    (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.productMap i i'
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim (fun l => i (v l)) fun l => i' (w l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.productMap i i'
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) =
      Sum.elim (fun l => i (v l)) fun l => i' (w l) := by
    funext s
    cases s <;> simp
  rw [h]

private theorem lmul_aeval_tensor {A B : Type} (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.lmul' S.E
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim v w) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.lmul' S.E
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) = Sum.elim v w := by
    funext s
    cases s <;> simp
  rw [h]

theorem aeval_rho_eq_zero_of_sigma (hσ : Homogeneous2 σ) (hDataZ : ZerosArePoints S σ) {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0)
    (hx : ∀ i, aeval x (σ i) = 0) (i : S.ι) : aeval x (S.ρ i) = 0 := by
  have := aeval_eq_zero_of_vanishes_on_base_points S (q := map (algebraMap S.k S.E) (S.ρ i)) (fun y hy0 hy => by
    obtain ⟨P, hP⟩ := hDataZ y hy0 hy
    rw [aeval_map_algebraMap]
    exact importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous hP i) hx0 hx
  rwa [aeval_map_algebraMap] at this

end Transfer

section Laws

private theorem exists_tensor_embeddings_derivation (D : Derivation S.E L L) :
    ∃ (K2 : Type) (_ : Field K2) (_ : Algebra S.k K2) (_ : Algebra S.E K2) (_ : IsScalarTower S.k S.E K2)
      (i i' : L →ₐ[S.E] K2) (D' : Derivation S.E K2 K2), Function.Injective (Algebra.TensorProduct.productMap i i') ∧
        (∀ a, D' (i a) = i (D a)) ∧ ∀ c, D' (i' c) = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K2, _, _, _, _, i, i', hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E L L
  obtain ⟨D', h1, h2⟩ := UsesStepsOfStabilizerClosure.exists_common_derivation_extension i i' hi D 0
  exact ⟨K2, inferInstance, inferInstance, inferInstance, inferInstance, i, i', D', hi, h1, fun c => by
    rw [h2, Derivation.zero_apply, map_zero]⟩

private def diagonalDerivPairing (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L) (D : L → L) :
    L :=
  ∑ m, aeval x (diagonal2 (pderiv (Sum.inl m) p)) * D (x m)

private theorem cotangentPairing_eq (lam : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (o i : Fin (S.r + 1)) (x : Fin (S.r + 1) → L) (D : L → L) :
    cotangentPairing lam o i x D =
      aeval x (diagonal2 (lam o)) * diagonalDerivPairing S (lam i) x D - aeval x (diagonal2 (lam i)) * diagonalDerivPairing S (lam o) x D := by
  simp only [cotangentPairing, crossDerivTerm, diagonalDerivPairing, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem diagonalDerivPairing_mul (p q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L)
    (D : L → L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) (map (algebraMap S.k S.E) p * map (algebraMap S.k S.E) q)) *
        D (x m) = aeval x (diagonal2 p) * diagonalDerivPairing S q x D + aeval x (diagonal2 q) * diagonalDerivPairing S p x D := by
  simp only [Derivation.leibniz, pderiv_map, smul_eq_mul, map_add, map_mul, aeval_map_algebraMap, diagonalDerivPairing,
    ← aeval_diagonal, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem law_coord_proportional (hσ : Homogeneous2 σ) (hDataZ : ZerosArePoints S σ) (hL : LawRepresentsDifference S σ law)
    {e : Fin (S.r + 1) → S.E} {chartIndex4 : Fin (S.r + 1)} (he : (0 : S.G.RationalPoint2 S.E).Has2 e) (he₀ : e chartIndex4 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (j : Fin n) (l : Fin (S.r + 1)) :
    aeval x (diagonal2 (law j l)) = algebraMap S.E L (e l) * aeval x (diagonal2 (law j chartIndex4)) := by
  have := aeval_eq_zero_of_vanishes_on_base_points S (q := map (algebraMap S.k S.E) (diagonal2 (law j l)) -
    C (e l) * map (algebraMap S.k S.E) (diagonal2 (law j chartIndex4))) ?_ hx0 hx
  · rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at this
    exact this
  · intro y hy0 hy
    obtain ⟨P, hP⟩ := hDataZ y hy0 hy
    have hPSigma : P.On2 σ := (importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hσ hP).2 hy
    obtain ⟨-, hs⟩ := hL P P y y hPSigma hPSigma hP hP
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, aeval_diagonal, aeval_diagonal,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : ∀ l', aeval (Sum.elim y y) (law j l') = 0
    · rw [hz l, hz chartIndex4, mul_zero, sub_zero]
    · push Not at hz
      obtain ⟨l1, hlMem8⟩ := hz
      have h0 := hs j l1 hlMem8
      rw [sub_self] at h0
      obtain ⟨u, -, hu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul he h0
      have h1 := congrFun hu l
      have h2 := congrFun hu chartIndex4
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, he₀]
      ring

private theorem derivPairing_eq_zero_of_vanishing {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) F) * D (x m) = 0 := by
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, hD2Zero⟩ := exists_tensor_embeddings_derivation S D
  have hT := tensor_aeval_eq_zero S hF hx0 hx hx0 hx
  have hK : aeval (Sum.elim (fun l => i (x l)) fun l => i' (x l)) F = 0 := by
    rw [← productMap_aeval_tensor S i i', hT, map_zero]
  have hDApplied := congrArg D' hK
  rw [FieldDerivations.map_aeval_of_intertwining, map_zero, Fintype.sum_sum_type] at hDApplied
  simp only [Sum.elim_inl, Sum.elim_inr, hD1, hD2Zero, smul_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero] at hDApplied
  let tt : L ⊗[S.E] L := ∑ m, aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
    (pderiv (Sum.inl m) F) * (D (x m) ⊗ₜ[S.E] (1 : L))
  have hProductZero : Algebra.TensorProduct.productMap i i' tt = 0 := by
    simp only [tt, map_sum, map_mul, productMap_aeval_tensor, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one]
    exact hDApplied
  have h0 : tt = 0 := hi (hProductZero.trans (map_zero _).symm)
  have := congrArg (Algebra.TensorProduct.lmul' S.E) h0
  simp only [tt, map_sum, map_mul, lmul_aeval_tensor, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact this

end Laws

theorem logForm_eq_law_pairing (hΛ : ∀ b, S.ω.Λ b = ∅) (hσ : Homogeneous2 σ) (hDataZ : ZerosArePoints S σ) (hL : LawRepresentsDifference S σ law)
    {e : Fin (S.r + 1) → S.E} {chartIndex4 : Fin (S.r + 1)} (he : (0 : S.G.RationalPoint2 S.E).Has2 e) (he₀ : e chartIndex4 = 1)
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (hxo : x o = 1) (hx : ∀ i, aeval x (σ i) = 0)
    (D : Derivation S.E L L) (j : Fin n) (a : Fin S.ω.g) :
    aeval x (diagonal2 (law j chartIndex4)) ^ 2 * S.ω.value2 a o x D =
      ∑ i, algebraMap S.E L (aeval e (S.ω.c a chartIndex4 i)) * cotangentPairing (law j) chartIndex4 i x D := by
  classical
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
  set g := aeval x (diagonal2 (law j chartIndex4)) with hgDef2
  have hAevalLaw : ∀ l, aeval x (diagonal2 (law j l)) = algebraMap S.E L (e l) * g := fun l =>
    law_coord_proportional S hσ hDataZ hL he he₀ hx0 hx j l
  have hqv : ∀ l, cotangentPairing (law j) chartIndex4 l x D =
      g * (diagonalDerivPairing S (law j l) x D - algebraMap S.E L (e l) * diagonalDerivPairing S (law j chartIndex4) x D) := fun l => by
    rw [cotangentPairing_eq, hAevalLaw l, ← hgDef2]
    ring
  by_cases hg : g = 0
  · simp only [hqv, hg]
    simp
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, hJointSurj⟩ := exists_tensor_embeddings_derivation S D
  obtain ⟨Z, hZEq⟩ : ∃ Z : Fin (S.r + 1) → L ⊗[S.E] L, Z = fun l =>
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (map (algebraMap S.k S.E) (law j l)) := ⟨_, rfl⟩
  obtain ⟨v, hvEq⟩ : ∃ v : Fin (S.r + 1) → K2, v = fun l => i (x l) := ⟨_, rfl⟩
  obtain ⟨v', hvPrimeDef⟩ : ∃ v' : Fin (S.r + 1) → K2, v' = fun l => i' (x l) := ⟨_, rfl⟩
  obtain ⟨z, hzEq2⟩ : ∃ z : Fin (S.r + 1) → K2, z = fun l => Algebra.TensorProduct.productMap i i' (Z l) :=
    ⟨_, rfl⟩
  have hz : ∀ l, z l = aeval (Sum.elim v v') (law j l) := fun l => by
    rw [hzEq2, hZEq, hvEq, hvPrimeDef]
    show Algebra.TensorProduct.productMap i i' (aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L))
      fun l => (1 : L) ⊗ₜ[S.E] x l) (map (algebraMap S.k S.E) (law j l))) = _
    rw [productMap_aeval_tensor S i i' x x, aeval_map_algebraMap]
  have hRhoZero : ∀ l, aeval v (S.ρ l) = 0 := fun l => by
    have := congrArg (i.restrictScalars S.k) (aeval_rho_eq_zero_of_sigma S hσ hDataZ hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [hvEq]
    exact this
  have hRhoEvalZero2 : ∀ l, aeval v' (S.ρ l) = 0 := fun l => by
    have := congrArg (i'.restrictScalars S.k) (aeval_rho_eq_zero_of_sigma S hσ hDataZ hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [hvPrimeDef]
    exact this
  have hvo : v o = 1 := by simp [hvEq, hxo]
  have hvPrimeOne : v' o = 1 := by simp [hvPrimeDef, hxo]
  obtain ⟨pointV, hPointV⟩ := importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hRhoZero ⟨o, hΛ o, by rw [hvo]; exact one_ne_zero⟩
  obtain ⟨pointW, hPointW⟩ := importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hRhoEvalZero2 ⟨o, hΛ o, by rw [hvPrimeOne]; exact one_ne_zero⟩
  have hzNe : z chartIndex4 ≠ 0 := by
    intro h0
    apply hg
    have h1 : Z chartIndex4 = 0 := hi ((congrFun hzEq2 chartIndex4).symm.trans h0 |>.trans (map_zero _).symm)
    have := congrArg (Algebra.TensorProduct.lmul' S.E) h1
    rw [hZEq, map_zero] at this
    beta_reduce at this
    rw [lmul_aeval_tensor, aeval_map_algebraMap] at this
    rw [hgDef2, aeval_diagonal]
    exact this
  obtain ⟨j', l', hjl⟩ := S.G.complete K2 pointV pointW v v' hPointV hPointW
  let w : Fin (S.r + 1) → K2 := fun l => aeval (Sum.elim v v') (S.G.law j' l)
  have hw : ((S.G.group K2).sub pointV pointW).Has2 w := S.G.sound K2 pointV pointW v v' hPointV hPointW j' l' hjl
  have hCrossMul : ∀ a b, z a * w b = z b * w a := by
    intro a b
    let N : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
      map (algebraMap S.k S.E) (law j a) * map (algebraMap S.k S.E) (S.G.law j' b) -
        map (algebraMap S.k S.E) (law j b) * map (algebraMap S.k S.E) (S.G.law j' a)
    have hN : ∀ a0 base_specialization : Fin (S.r + 1) → S.E, a0 ≠ 0 → base_specialization ≠ 0 → (∀ i, aeval a0 (σ i) = 0) →
        (∀ i, aeval base_specialization (σ i) = 0) → aeval (Sum.elim a0 base_specialization) N = 0 := by
      intro a0 base_specialization ha0 hbMem32 ha hb
      obtain ⟨P, hP⟩ := hDataZ a0 ha0 ha
      obtain ⟨Q, hQ⟩ := hDataZ base_specialization hbMem32 hb
      obtain ⟨-, hs⟩ := hL P Q a0 base_specialization ((importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hσ hP).2 ha)
        ((importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hσ hQ).2 hb) hP hQ
      simp only [N, map_sub, map_mul, aeval_map_algebraMap]
      by_cases hLtOne : ∀ l, aeval (Sum.elim a0 base_specialization) (law j l) = 0
      · rw [hLtOne a, hLtOne b]
        ring
      by_cases hz2 : ∀ l, aeval (Sum.elim a0 base_specialization) (S.G.law j' l) = 0
      · rw [hz2 a, hz2 b]
        ring
      push Not at hLtOne hz2
      obtain ⟨l1, hlMem8⟩ := hLtOne
      obtain ⟨routing_lower_bound, hSecondMem6⟩ := hz2
      obtain ⟨u, -, hu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul (hs j l1 hlMem8) (S.G.sound S.E P Q a0 base_specialization hP hQ j' routing_lower_bound hSecondMem6)
      have h1 := congrFun hu a
      have h2 := congrFun hu b
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      ring
    have hT := tensor_aeval_eq_zero S hN hx0 hx hx0 hx
    have hK := congrArg (Algebra.TensorProduct.productMap i i') hT
    rw [productMap_aeval_tensor, map_zero] at hK
    simp only [N, map_sub, map_mul, aeval_map_algebraMap] at hK
    rw [hz a, hz b]
    rw [← hvEq, ← hvPrimeDef] at hK
    exact sub_eq_zero.mp hK
  have hwo : w chartIndex4 ≠ 0 := by
    intro h0
    apply hw.ne_zero_of_ne_zero
    funext b
    have := hCrossMul chartIndex4 b
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hzNe
  let zNormalized : Fin (S.r + 1) → K2 := fun l => z l / z chartIndex4
  have hNormalizeW : zNormalized = (w chartIndex4)⁻¹ • w := funext fun l => by
    simp only [zNormalized, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff hzNe]
    have := hCrossMul chartIndex4 l
    field_simp
    linear_combination -this
  have hSubProp : ((S.G.group K2).sub pointV pointW).Has2 zNormalized := by
    rw [hNormalizeW]
    exact hw.smul (inv_ne_zero hwo)
  have hNormalizedInChart : S.ω.InChart2 chartIndex4 zNormalized := ⟨hΛ chartIndex4, div_self hzNe, importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous hSubProp⟩
  have hWV : S.ω.InChart2 o v := ⟨hΛ o, hvo, hRhoZero⟩
  have hvPrimeChart : S.ω.InChart2 o v' := ⟨hΛ o, hvPrimeOne, hRhoEvalZero2⟩
  let D2 : Derivation S.k K2 K2 := D'.restrictScalars S.k
  have hMapSub := (importedLogForms.importedGroupLaw.tripleForm S.G S.homogeneous a D2).map_sub pointV pointW
  rw [importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a D2 hPointV hWV,
    importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a D2 hPointW hvPrimeChart] at hMapSub
  erw [importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a D2 hSubProp hNormalizedInChart] at hMapSub
  have hValuePrimeZero : S.ω.value2 a o v' D2 = 0 := by
    unfold importedLogForms.value2
    refine Finset.sum_eq_zero fun l _ => ?_
    show aeval v' (S.ω.c a o l) * D' (v' l) = 0
    simp only [hvPrimeDef, hJointSurj, mul_zero]
  have hcomm : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = i (aeval x q) := fun q => by
    have := (AlgHom.comp_apply (i.restrictScalars S.k) (aeval x) q).symm
    rw [comp_aeval] at this
    rw [hvEq]
    exact this.symm
  have hValueEq : S.ω.value2 a o v D2 = i (S.ω.value2 a o x D) := by
    unfold importedLogForms.value2
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show aeval v (S.ω.c a o l) * D' (v l) = _
    rw [hcomm, map_mul]
    congr 1
    simp only [hvEq, hD1]
  rw [hValuePrimeZero, sub_zero, hValueEq] at hMapSub
  set ζ := z chartIndex4 with hζ
  have hNormalizeZ : zNormalized = ζ⁻¹ • z := funext fun l => by
    simp only [zNormalized, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hζ]
  have hExpand : ζ ^ (S.ω.M + 2) * i (S.ω.value2 a o x D) =
      ∑ l, aeval z (S.ω.c a chartIndex4 l) * (ζ * D' (z l) - z l * D' ζ) := by
    rw [← hMapSub]
    unfold importedLogForms.value2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ζ ^ (S.ω.M + 2) * (aeval zNormalized (S.ω.c a chartIndex4 l) * D' (zNormalized l)) = _
    have hA : aeval zNormalized (S.ω.c a chartIndex4 l) = (ζ⁻¹) ^ S.ω.M * aeval z (S.ω.c a chartIndex4 l) := by
      rw [hNormalizeZ, aeval_smul_of_homogeneous (S.ω.homogeneous a chartIndex4 l)]
    have hC : zNormalized l * ζ = z l := div_mul_cancel₀ (z l) hzNe
    have hB : ζ * D' (zNormalized l) = D' (z l) - zNormalized l * D' ζ := by
      have h := D'.leibniz (zNormalized l) ζ
      rw [hC, smul_eq_mul, smul_eq_mul] at h
      rw [h]
      ring
    have hP : ζ ^ (S.ω.M + 2) * (ζ⁻¹) ^ S.ω.M = ζ ^ 2 := by
      rw [pow_add, mul_comm (ζ ^ S.ω.M), mul_assoc, ← mul_pow, mul_inv_cancel₀ hzNe, one_pow, mul_one]
    linear_combination (ζ ^ (S.ω.M + 2) * D' (zNormalized l)) * hA + (aeval z (S.ω.c a chartIndex4 l) * D' (zNormalized l)) * hP +
      (aeval z (S.ω.c a chartIndex4 l) * ζ) * hB - (aeval z (S.ω.c a chartIndex4 l) * D' ζ) * hC
  rw [hζ] at hExpand
  obtain ⟨mainStatement, hTensorCoords⟩ : ∃ mainStatement : Fin (S.r + 1) → L ⊗[S.E] L, mainStatement = fun l => ∑ m,
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (pderiv (Sum.inl m) (map (algebraMap S.k S.E) (law j l))) * (D (x m) ⊗ₜ[S.E] (1 : L)) := ⟨_, rfl⟩
  have hProdMapD : ∀ l, Algebra.TensorProduct.productMap i i' (mainStatement l) = D' (z l) := fun l => by
    rw [hz l, (aeval_map_algebraMap S.E _ _).symm, FieldDerivations.map_aeval_of_intertwining, Fintype.sum_sum_type, hTensorCoords]
    simp only [Sum.elim_inl, Sum.elim_inr, hvEq, hvPrimeDef, hD1, hJointSurj, smul_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, productMap_aeval_tensor,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have hProdMapZ : ∀ l, Algebra.TensorProduct.productMap i i' (Z l) = z l := fun l => by rw [hzEq2]
  have hProdMapAeval : ∀ l, Algebra.TensorProduct.productMap i i' (aeval Z (map (algebraMap S.k S.E) (S.ω.c a chartIndex4 l))) =
      aeval z (S.ω.c a chartIndex4 l) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap, hzEq2]
  have hProdMapValue : Algebra.TensorProduct.productMap i i' (S.ω.value2 a o x D ⊗ₜ[S.E] (1 : L)) =
      i (S.ω.value2 a o x D) := by
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  obtain ⟨diffElem, hDiffEq⟩ : ∃ diffElem : L ⊗[S.E] L, diffElem = Z chartIndex4 ^ (S.ω.M + 2) * (S.ω.value2 a o x D ⊗ₜ[S.E] (1 : L)) -
      ∑ l, aeval Z (map (algebraMap S.k S.E) (S.ω.c a chartIndex4 l)) * (Z chartIndex4 * mainStatement l - Z l * mainStatement chartIndex4) := ⟨_, rfl⟩
  have hDiffZero : diffElem = 0 := by
    apply hi
    rw [map_zero, hDiffEq, map_sub, map_mul, map_pow, map_sum, hProdMapValue, hProdMapZ]
    simp only [map_mul, map_sub, hProdMapAeval, hProdMapD, hProdMapZ]
    linear_combination hExpand
  have hLmulZ : ∀ l, Algebra.TensorProduct.lmul' S.E (Z l) = algebraMap S.E L (e l) * g := fun l => by
    rw [hZEq]
    beta_reduce
    rw [lmul_aeval_tensor, aeval_map_algebraMap, ← aeval_diagonal, hAevalLaw l]
  have hTensorMul : ∀ l, Algebra.TensorProduct.lmul' S.E (mainStatement l) = diagonalDerivPairing S (law j l) x D := fun l => by
    rw [hTensorCoords]
    beta_reduce
    rw [map_sum]
    unfold diagonalDerivPairing
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, lmul_aeval_tensor, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pderiv_map, aeval_map_algebraMap,
      aeval_diagonal]
  have hcx : ∀ l, Algebra.TensorProduct.lmul' S.E (aeval Z (map (algebraMap S.k S.E) (S.ω.c a chartIndex4 l))) =
      g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a chartIndex4 l)) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
    simp only [hLmulZ]
    rw [show (fun l => algebraMap S.E L (e l) * g) = g • (algebraMap S.E L ∘ e) from
      funext fun l => by simp [mul_comm], aeval_smul_of_homogeneous (S.ω.homogeneous a chartIndex4 l),
      aeval_algebraMap_apply L e]
  have hLmulDiff : Algebra.TensorProduct.lmul' S.E diffElem = g ^ (S.ω.M + 2) * S.ω.value2 a o x D -
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a chartIndex4 l))) *
        (g * diagonalDerivPairing S (law j l) x D - (algebraMap S.E L (e l) * g) * diagonalDerivPairing S (law j chartIndex4) x D) := by
    rw [hDiffEq, map_sub, map_mul, map_pow, map_sum, hLmulZ, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he₀,
      map_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hcx, map_sub, map_mul, map_mul, hLmulZ, hLmulZ, hTensorMul, hTensorMul, he₀, map_one, one_mul]
  have hfin := hLmulDiff.symm.trans ((congrArg (Algebra.TensorProduct.lmul' S.E) hDiffZero).trans (map_zero _))
  simp only [hqv]
  apply mul_left_cancel₀ (pow_ne_zero S.ω.M hg)
  rw [Finset.mul_sum]
  have hsum : ∑ l, g ^ S.ω.M * (algebraMap S.E L (aeval e (S.ω.c a chartIndex4 l)) *
      (g * (diagonalDerivPairing S (law j l) x D - algebraMap S.E L (e l) * diagonalDerivPairing S (law j chartIndex4) x D))) =
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a chartIndex4 l))) *
        (g * diagonalDerivPairing S (law j l) x D - (algebraMap S.E L (e l) * g) * diagonalDerivPairing S (law j chartIndex4) x D) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  linear_combination hfin

theorem pairing_cross_eq (hσ : Homogeneous2 σ) (hDataZ : ZerosArePoints S σ) (hL : LawRepresentsDifference S σ law)
    {e : Fin (S.r + 1) → S.E} {chartIndex4 : Fin (S.r + 1)} (he : (0 : S.G.RationalPoint2 S.E).Has2 e) (he₀ : e chartIndex4 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) (j j' : Fin n)
    (i : Fin (S.r + 1)) :
    aeval x (diagonal2 (law j' chartIndex4)) ^ 2 * cotangentPairing (law j) chartIndex4 i x D =
      aeval x (diagonal2 (law j chartIndex4)) ^ 2 * cotangentPairing (law j') chartIndex4 i x D := by
  let M : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) (law j i) * map (algebraMap S.k S.E) (law j' chartIndex4) -
      map (algebraMap S.k S.E) (law j' i) * map (algebraMap S.k S.E) (law j chartIndex4)
  have hM : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) M = 0 := by
    intro a b ha0 hbMem32 ha hb
    obtain ⟨P, hP⟩ := hDataZ a ha0 ha
    obtain ⟨Q, hQ⟩ := hDataZ b hbMem32 hb
    obtain ⟨-, hs⟩ := hL P Q a b ((importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hσ hP).2 ha) ((importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hσ hQ).2 hb)
      hP hQ
    simp only [M, map_sub, map_mul, aeval_map_algebraMap]
    by_cases hz : ∀ l, aeval (Sum.elim a b) (law j l) = 0
    · rw [hz i, hz chartIndex4]
      ring
    by_cases hz' : ∀ l, aeval (Sum.elim a b) (law j' l) = 0
    · rw [hz' i, hz' chartIndex4]
      ring
    push Not at hz hz'
    obtain ⟨l1, hlMem8⟩ := hz
    obtain ⟨routing_lower_bound, hSecondMem6⟩ := hz'
    obtain ⟨u, -, hu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul (hs j l1 hlMem8) (hs j' routing_lower_bound hSecondMem6)
    have h1 := congrFun hu i
    have h2 := congrFun hu chartIndex4
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    ring
  have hd := derivPairing_eq_zero_of_vanishing S hM hx0 hx D
  simp only [M, map_sub, Finset.sum_sub_distrib, sub_mul] at hd
  rw [diagonalDerivPairing_mul, diagonalDerivPairing_mul] at hd
  rw [cotangentPairing_eq, cotangentPairing_eq, law_coord_proportional S hσ hDataZ hL he he₀ hx0 hx j i,
    law_coord_proportional S hσ hDataZ hL he he₀ hx0 hx j' i]
  rw [law_coord_proportional S hσ hDataZ hL he he₀ hx0 hx j i, law_coord_proportional S hσ hDataZ hL he he₀ hx0 hx j' i] at hd
  linear_combination (aeval x (diagonal2 (law j chartIndex4)) * aeval x (diagonal2 (law j' chartIndex4))) * hd

end ArithmeticResults.LogCotangent2.AdditionLawIdentities
