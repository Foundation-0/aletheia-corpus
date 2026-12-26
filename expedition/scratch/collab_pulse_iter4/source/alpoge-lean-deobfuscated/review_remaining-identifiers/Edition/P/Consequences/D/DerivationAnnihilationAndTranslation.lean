/- Reading edition
An automorphism sends a generating point Z to a translate of Z. Prove it fixes
Ψ when the specified derivations annihilate the normalized coordinates of Ψ.
Extend the automorphisms to a common field and expand derivations in a basis.
-/

module
public import P.Consequences.D.DerivationwiseStepRelations
public import P.Consequences.D.DerivationRanksAndTranscendenceDegree
public import P.Consequences.T.TensorDomainsOverAlgebraicallyClosedFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PointRelationConstruction
open MvPolynomial TensorProduct

namespace TranslationInvariance

theorem exists_common_field_extending_auts (k E K₀ K : Type) [Field k] [Field E] [IsAlgClosed E] [Field K₀] [Field K]
    [Algebra k E] [Algebra E K₀] [Algebra E K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (i' : K →ₐ[E] K₂), ∀ (g₀ : K₀ ≃ₐ[E] K₀) (g : K ≃ₐ[E] K),
        ∃ σ : K₂ →ₐ[E] K₂, (∀ x, σ (i x) = i (g₀ x)) ∧ ∀ y, σ (i' y) = i' (g y) := by
  haveI := SpecialisationsClosedUnderSubAdd.is_domain_tensor_of_is_alg_closed (E := E) (A := K₀) (B := K)
  letI : Algebra k (FractionRing (K₀ ⊗[E] K)) :=
    ((algebraMap E (FractionRing (K₀ ⊗[E] K))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K₀ ⊗[E] K), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K₀ →ₐ[E] K₀ ⊗[E] K),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K →ₐ[E] K₀ ⊗[E] K),
    fun g₀ g => ?_⟩
  let e : K₀ ⊗[E] K ≃ₐ[E] K₀ ⊗[E] K := Algebra.TensorProduct.congr g₀ g
  let σ : FractionRing (K₀ ⊗[E] K) ≃+* FractionRing (K₀ ⊗[E] K) :=
    IsFractionRing.ringEquivOfRingEquiv (e : K₀ ⊗[E] K ≃+* K₀ ⊗[E] K)
  have hσ : ∀ t, σ (algebraMap (K₀ ⊗[E] K) _ t) = algebraMap _ (FractionRing (K₀ ⊗[E] K)) (e t) := fun t =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ t
  refine ⟨{ (σ : FractionRing (K₀ ⊗[E] K) →+* FractionRing (K₀ ⊗[E] K)) with
    commutes' := fun c => ?_ }, fun x => ?_, fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_apply E (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K))]
    show σ _ = _
    rw [hσ, e.commutes]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (x ⊗ₜ[E] (1 : K))) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (g₀ x ⊗ₜ[E] (1 : K))
    rw [hσ]
    simp [e]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] y)) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] g y)
    rw [hσ]
    simp [e]

theorem exists_row_combination_of_annihilator {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : κ → ι → F) (u : ι → F) (h : ∀ β : ι → F, (∀ k, ∑ j, β j * A k j = 0) → ∑ j, β j * u j = 0) :
    ∃ ℓ : κ → F, ∀ j, u j = ∑ k, ℓ k * A k j := by
  let f : (ι → F) →ₗ[F] (κ → F) := LinearMap.pi fun k => ∑ j, A k j • LinearMap.proj j
  let g : Module.Dual F (ι → F) := ∑ j, u j • LinearMap.proj j
  have hf : ∀ β k, f β k = ∑ j, β j * A k j := fun β k => by
    simp [f, LinearMap.sum_apply, mul_comm]
  have hg : ∀ β, g β = ∑ j, β j * u j := fun β => by
    simp [g, LinearMap.sum_apply, mul_comm]
  have hmem : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro β hβ
    rw [hg]
    exact h β fun k => by rw [← hf]; exact congrFun (LinearMap.mem_ker.1 hβ) k
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨fun k => φ (Pi.single k 1), fun j => ?_⟩
  have h1 : g (Pi.single j 1) = φ (f (Pi.single j 1)) := by rw [← hφ]; rfl
  have h2 : f (Pi.single j 1) = ∑ k, A k j • Pi.single k 1 := by
    funext k'
    rw [hf]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hg, h2, map_sum] at h1
  simpa [Pi.single_apply, mul_comm] using h1

theorem derivation_map_eq_sum_basis {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] (i : L →ₐ[E] M) {n : ℕ} {t : Fin n → L} (ht : IsTranscendenceBasis E t)
    (v : Fin n → Derivation E L L) (hWitness : ∀ a b, v a (t b) = if a = b then 1 else 0) (D : Derivation E M M)
    (f : L) : D (i f) = ∑ a, D (i (t a)) * i (v a f) := by
  letI : Algebra L M := i.toRingHom.toAlgebra
  haveI : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  exact SpecialisationsClosedUnderSubAdd.derivation_eq_sum_dual_basis ht v hWitness D f

end TranslationInvariance

namespace TranslationInvariance

theorem sum_smul_derivation_apply {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ} (β : Fin n → L)
    (v : Fin n → Derivation E L L) (x : L) : (∑ m, β m • v m) x = ∑ m, β m * v m x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := L) (M := L)) (fun m => β m • v m)
    Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem annihilates_span_of_annihilates {E M ι : Type} [Field E] [Field M] [Algebra E M] {g : ℕ} (lam : Fin g → E)
    (w : ι → Fin g → M) (hw : ∀ j, ∑ a, lam a • w j a = 0) {x : Fin g → M}
    (hx : x ∈ Submodule.span M (Set.range w)) : ∑ a, lam a • x a = 0 := by
  let φ : (Fin g → M) →ₗ[M] M := ∑ a, algebraMap E M (lam a) • LinearMap.proj a
  have hφ : ∀ z, φ z = ∑ a, lam a • z a := fun z => by
    simp [φ, LinearMap.sum_apply, Algebra.smul_def]
  have hle : Submodule.span M (Set.range w) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.2 ((hφ _).trans (hw j)))
  exact (hφ x).symm.trans (LinearMap.mem_ker.1 (hle hx))

end TranslationInvariance

variable (S : ProductCompatibility) {K K₀ K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

namespace TranslationInvariance

theorem log_deriv_map_eq_sum_basis (i : K₀ →ₐ[S.E] K₂) {n : ℕ} {t : Fin n → K₀} (ht : IsTranscendenceBasis S.E t)
    (v : Fin n → Derivation S.E K₀ K₀) (hWitness : ∀ a b, v a (t b) = if a = b then 1 else 0)
    (D : Derivation S.E K₂ K₂) (P : S.G.RationalPoint2 K₀) (a : Fin S.ω.g) :
    S.logDerivative D (S.G.map S.homogeneous (i.restrictScalars S.k) P) a =
      ∑ m, D (i (t m)) * i (S.logDerivative (v m) P a) := by
  obtain ⟨o, x, ho, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous P
  have hRestrict : S.ω.InChart2 o fun l => (i.restrictScalars S.k) (x l) :=
    ⟨ho.1, show i (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, ho.2.2 j, map_zero]⟩
  simp only [ProductCompatibility.logDerivative]
  rw [S.G.sum_term_eq_triple_form S.homogeneous a _ (S.G.map_has_coords S.homogeneous _ hx) hRestrict]
  have hv' : ∀ m, S.G.tripleForm S.homogeneous a ((v m).restrictScalars S.k) P =
      S.ω.value2 a o x ((v m).restrictScalars S.k) := fun m => S.G.sum_term_eq_triple_form S.homogeneous a _ hx ho
  simp only [hv', importedLogForms.value2, Derivation.restrictScalars_apply, SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4,
    AlgHom.restrictScalars_apply]
  have hD : ∀ l, D (i (x l)) = ∑ m, D (i (t m)) * i (v m (x l)) := fun l =>
    derivation_map_eq_sum_basis i ht v hWitness D (x l)
  simp only [hD, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (aeval fun l => i (x l)) (S.ω.c a o l) = i (aeval x (S.ω.c a o l)) from
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (i.restrictScalars S.k) x _]
  ring

end TranslationInvariance

namespace TranslationInvariance

theorem map_const_of_alg_hom {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (f : K₀ →ₐ[S.E] L) (c : S.G.RationalPoint2 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K₀ c) = S.const L c := by
  unfold ProductCompatibility.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.map_map2, e]

theorem dual_eq_zero_of_support (Y : S.G.RationalPoint2 K) (hYSteps : S.UsesStepsOf Y Y) (Z : S.G.RationalPoint2 K₀) (hDataZ : S.Generates2 Z) {c : K₀}
    (hc : ∀ D : Derivation S.E K₀ K₀, UsesStepsAt S Y D Z → D c = 0) (i : K₀ →ₐ[S.E] K₂) (i' : K →ₐ[S.E] K₂)
    (D : Derivation S.E K₂ K₂)
    (hD : S.logDerivative D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) =
      S.logDerivative D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)) : D (i c) = 0 := by
  classical
  obtain ⟨o, ζ, ho, hζ, htop⟩ := hDataZ
  obtain ⟨n, t, ht⟩ := FieldDerivations.exists_finite_transcendence_basis (E := S.E) (C := K₀) (K := K₀) htop
  obtain ⟨bv, hbv⟩ := FieldDerivations.exists_dual_derivation_basis2 (E := S.E) (C := K₀) (K := K₀) ht
  obtain ⟨hFirstProp, p, e, lam, -, hNe, hLamSpec⟩ := S.exists_derivation_value_basis Y
  have he : ∀ j, ∃ D' : Derivation S.E K K, S.logDerivative D' Y = fun a => algebraMap S.E K (e j a) :=
    fun j => (hNe (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have hLamSum : ∀ k (w : Fin S.ω.g → S.E),
      (∃ D' : Derivation S.E K K, S.logDerivative D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, lam k a * w a = 0 := by
    intro k w hw
    have h1 := (hLamSpec S.E w).2 (by simpa using (hNe w).1 hw) k
    simpa [smul_eq_mul] using h1
  have hY' : ∀ coeffs28 : Fin S.ω.g → S.E, (∀ w : Fin S.ω.g → S.E,
      (∃ D' : Derivation S.E K K, S.logDerivative D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, coeffs28 a * w a = 0) →
      ∑ a, coeffs28 a • S.logDerivative D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y) a = 0 := by
    intro coeffs28 hDerivZero18
    have hmem := (S.derivation_values_span_iff i' (fun _ : Unit => Y)
      (fun _ => S.logDerivative D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y))).1 ⟨D, fun _ => rfl⟩
    have hProjMem := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := K₂) (φ := fun _ : Unit => Fin S.ω.g → K₂) ()) hmem
    rw [Submodule.map_span, ← Set.range_comp] at hProjMem
    refine annihilates_span_of_annihilates coeffs28 _ (fun D' => ?_) hProjMem
    simp only [Function.comp_apply, LinearMap.proj_apply]
    rw [show ∑ a, coeffs28 a • i' (S.logDerivative D' Y a) = i' (∑ a, coeffs28 a • S.logDerivative D' Y a) by
      simp [map_sum, map_smul], hYSteps coeffs28 hDerivZero18 D', map_zero]
  have hZ' : ∀ k, ∑ a, lam k a • S.logDerivative D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) a = 0 :=
    fun k => by rw [hD]; exact hY' (lam k) (hLamSum k)
  have hLinear : ∀ (β : Fin n → K₀) a, S.logDerivative (∑ m, β m • bv m) Z a = ∑ m, β m * S.logDerivative (bv m) Z a := by
    intro β a
    simp only [ProductCompatibility.logDerivative]
    rw [S.G.sum_term_eq_triple_form S.homogeneous a _ hζ ho]
    have hv' : ∀ m, S.G.tripleForm S.homogeneous a ((bv m).restrictScalars S.k) Z =
        S.ω.value2 a o ζ ((bv m).restrictScalars S.k) := fun m => S.G.sum_term_eq_triple_form S.homogeneous a _ hζ ho
    simp only [hv', importedLogForms.value2, Derivation.restrictScalars_apply, sum_smul_derivation_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  set A : Fin p → Fin n → K₀ := fun k m => ∑ a, lam k a • S.logDerivative (bv m) Z a
  have hKernel : ∀ β : Fin n → K₀, (∀ k, ∑ m, β m * A k m = 0) → ∑ m, β m * bv m c = 0 := by
    intro β hβ
    have hProp : UsesStepsAt S Y (∑ m, β m • bv m) Z := by
      intro coeffs28 hDerivZero18
      have hSpanMem : S.logDerivative (∑ m, β m • bv m) Z ∈
          Submodule.span K₀ (Set.range fun j a => algebraMap S.E K₀ (e j a)) := by
        refine (hLamSpec K₀ _).1 fun k => ?_
        rw [← hβ k]
        simp only [hLinear, A, Finset.smul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm]
      refine annihilates_span_of_annihilates coeffs28 _ (fun j => ?_) hSpanMem
      rw [show ∑ a, coeffs28 a • algebraMap S.E K₀ (e j a) = algebraMap S.E K₀ (∑ a, coeffs28 a * e j a) by
        simp [map_sum, Algebra.smul_def], hDerivZero18 (e j) (he j), map_zero]
    have h1 := hc _ hProp
    rwa [sum_smul_derivation_apply] at h1
  obtain ⟨ℓ, hℓ⟩ := exists_row_combination_of_annihilator A (fun m => bv m c) hKernel
  have hk : ∀ k, ∑ m, D (i (t m)) * i (A k m) = 0 := by
    intro k
    rw [← hZ' k]
    simp only [log_deriv_map_eq_sum_basis S i ht (fun m => bv m) hbv D Z, A, map_sum, map_smul, Finset.smul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm]
  rw [derivation_map_eq_sum_basis i ht (fun m => bv m) hbv D c]
  calc ∑ m, D (i (t m)) * i (bv m c) = ∑ m, D (i (t m)) * i (∑ k, ℓ k * A k m) :=
        Finset.sum_congr rfl fun m _ => by rw [← hℓ m]
    _ = ∑ k, i (ℓ k) * ∑ m, D (i (t m)) * i (A k m) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    _ = 0 := by simp [hk]

end TranslationInvariance

variable (S : ProductCompatibility) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem fixed_of_translation_and_annihilation (Y : S.G.RationalPoint2 K) (hY : S.Generates2 Y) (hYLe3 : S.UsesStepsOf Y Y) (S₀ : AddSubgroup (S.G.RationalPoint2 S.E))
    (hSubgroupEq : S.specialisations Y = S₀) (hDivisible11 : isDivisibleSubgroup S₀) (Z : S.G.RationalPoint2 K₀) (hDataZ : S.Generates2 Z)
    (hSubStab : S₀ ≤ S.specialisationStabilizer Z) (Ψ : S.G.RationalPoint2 K₀) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K₀} (hy : Ψ.Has2 y)
    (hb : y b = 1) (hDerivVanish3 : ∀ D : Derivation S.E K₀ K₀, UsesStepsAt S Y D Z → ∀ l, D (y l) = 0)
    {s : S.G.RationalPoint2 S.E} (hs : s ∈ S₀) (f : K₀ ≃ₐ[S.E] K₀)
    (hf : S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ := by
  classical
  have hsY : ∀ s' ∈ S₀, s' ∈ S.specialisationStabilizer Y := fun s' hs' => by
    rw [S.mem_stabilizer_iff2]
    intro p hp
    rw [hSubgroupEq] at hp ⊢
    exact S₀.add_mem hp hs'
  obtain ⟨stabilizerAction, hZTranslate⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hDataZ
  obtain ⟨actionOnY, hYSpec⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hY
  obtain ⟨K₂, _, _, _, _, i, i', hσ⟩ := TranslationInvariance.exists_common_field_extending_auts S.k S.E K₀ K
  set W := S.G.map S.homogeneous (i.restrictScalars S.k) Z - S.G.map S.homogeneous (i'.restrictScalars S.k) Y
    with hW
  obtain ⟨o', w, hwo, hw⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous W
  set F := IntermediateField.adjoin S.E (Set.range w)
  haveI : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap S.E F).injective
  have hAutExists : ∀ s' (hs' : s' ∈ S₀), ∃ σ : K₂ →ₐ[S.E] K₂,
      (∀ x, σ (i x) = i (stabilizerAction (.ofAdd ⟨s', hSubStab hs'⟩) x)) ∧ ∀ a ∈ F, σ a = a := by
    intro s' hs'
    obtain ⟨σ, hσi, hSigmaAction6⟩ := hσ (stabilizerAction (.ofAdd ⟨s', hSubStab hs'⟩)) (actionOnY (.ofAdd ⟨s', hsY s' hs'⟩))
    refine ⟨σ, hσi, ?_⟩
    have hMapEq2 : S.G.map S.homogeneous (σ.restrictScalars S.k) W = W := by
      have e1 : (σ.restrictScalars S.k).comp (i.restrictScalars S.k) = (i.restrictScalars S.k).comp
          (((stabilizerAction (.ofAdd ⟨s', hSubStab hs'⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
        AlgHom.ext hσi
      have e2 : (σ.restrictScalars S.k).comp (i'.restrictScalars S.k) = (i'.restrictScalars S.k).comp
          (((actionOnY (.ofAdd ⟨s', hsY s' hs'⟩) : K ≃ₐ[S.E] K) : K →ₐ[S.E] K).restrictScalars S.k) :=
        AlgHom.ext hSigmaAction6
      rw [hW, map_sub, S.G.map_map2, S.G.map_map2, e1, e2, ← S.G.map_map2, ← S.G.map_map2, hZTranslate, hYSpec, map_add, map_add,
        TranslationInvariance.map_const_of_alg_hom, TranslationInvariance.map_const_of_alg_hom]
      abel
    have hfix : ∀ l, σ (w l) = w l := by
      have h1 := S.G.map_has_coords S.homogeneous (σ.restrictScalars S.k) hw
      rw [hMapEq2] at h1
      obtain ⟨u, -, he⟩ := hw.exists_finite_approx_smul h1
      have hu : u = 1 := by
        have := congrFun he o'
        simp only [hwo.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one, AlgHom.restrictScalars_apply] at this
        exact this.symm
      intro l
      have := congrFun he l
      simpa [hu] using this
    intro a ha
    have hle : Algebra.adjoin S.E (Set.range w) ≤ AlgHom.equalizer σ (AlgHom.id S.E K₂) :=
      Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hfix l
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have h₁ : σ a₁ = a₁ := hle ha₁
    have h₂ : σ a₂ = a₂ := hle ha₂
    rw [map_div₀, h₁, h₂]
  have hderiv : ∀ l, ∀ D : Derivation S.E K₂ K₂, (∀ a ∈ F, D a = 0) → D (i (y l)) = 0 := by
    intro l D hDF
    refine TranslationInvariance.dual_eq_zero_of_support S Y hYLe3 Z hDataZ (fun D' hD' => hDerivVanish3 D' hD' l) i i' D ?_
    have hDerivZero : S.logDerivative D W = 0 := by
      funext a
      simp only [ProductCompatibility.logDerivative, Pi.zero_apply]
      rw [S.G.sum_term_eq_triple_form S.homogeneous a _ hw hwo]
      simp only [importedLogForms.value2, Derivation.restrictScalars_apply]
      exact Finset.sum_eq_zero fun l _ => by
        rw [hDF _ (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩), mul_zero]
    have hWY : W + S.G.map S.homogeneous (i'.restrictScalars S.k) Y = S.G.map S.homogeneous (i.restrictScalars S.k) Z :=
      by rw [hW]; exact sub_add_cancel _ _
    have h1 := log_derivative_add S D W (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)
    rwa [hWY, hDerivZero, zero_add] at h1
  have hFixY : ∀ l s' (hs' : s' ∈ S₀), stabilizerAction (.ofAdd ⟨s', hSubStab hs'⟩) (y l) = y l := by
    intro l
    obtain ⟨μ, hμ, hRoot⟩ : IsAlgebraic F (i (y l)) :=
      FieldDerivations.isAlgebraic_of_derivations_zero (E := F) (K := K₂) fun D =>
        hderiv l (D.restrictScalars S.E) fun a ha => D.map_algebraMap ⟨a, ha⟩
    let τ' : Multiplicative S₀ →* (K₀ ≃ₐ[S.E] K₀) :=
      stabilizerAction.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion hSubStab))
    have hroots : {θ : K₂ | Polynomial.aeval θ μ = 0}.Finite := by
      have hm : μ.map (algebraMap F K₂) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F K₂).injective).2 hμ
      refine ((μ.map (algebraMap F K₂)).roots.toFinset.finite_toSet).subset fun θ hθ => ?_
      simp only [Set.mem_setOf_eq] at hθ
      simp [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hθ]
    have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • y l).Finite := by
      refine (hroots.preimage i.injective.injOn).subset ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨σ, hσi, hSigmaSpec⟩ := hAutExists _ (Multiplicative.toAdd b).2
      show Polynomial.aeval (i (τ' b • y l)) μ = 0
      have hb : τ' b • y l = stabilizerAction (.ofAdd ⟨_, hSubStab (Multiplicative.toAdd b).2⟩) (y l) := rfl
      let sigmaAlg : K₂ →ₐ[F] K₂ := { σ.toRingHom with commutes' := fun a => hSigmaSpec a a.2 }
      have hSigmaApply : σ (i (y l)) = sigmaAlg (i (y l)) := rfl
      rw [hb, ← hσi, hSigmaApply, Polynomial.aeval_algHom_apply, hRoot, map_zero]
    intro s' hs'
    exact isDivisibleSubgroup.fixed_of_finite_orbit hDivisible11 τ' hfin (.ofAdd ⟨s', hs'⟩)
  have hfτ : (f : K₀ →ₐ[S.E] K₀) = (stabilizerAction (.ofAdd ⟨s, hSubStab hs⟩) : K₀ →ₐ[S.E] K₀) :=
    ProductCompatibility.SpecialisationLemmas.Generates2.algHom_ext_of_map_eq S hDataZ (by rw [hf, hZTranslate])
  have hfy : (fun l => ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (y l)) = y := by
    funext l
    rw [AlgHom.restrictScalars_apply, hfτ]
    exact hFixY l s hs
  have h1 := S.G.map_has_coords S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) hy
  rw [hfy] at h1
  exact importedLogForms.RationalPoint2.Has2.ext h1 hy

end ArithmeticResults.LogCotangent2.PointRelationConstruction
