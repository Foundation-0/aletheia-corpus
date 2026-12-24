/- Reading edition
Relates injectivity of polynomial evaluation through a subring, pulls integer polynomial
representations back along injective maps, and combines earlier inputs into equivariant
basis changes and a final assembled statement.
-/

import P.PureShimura.L.LocalizationEtaleAndBoundMonotonicity
import P.SpecialPoints.J.JacobsonLocalizationAndFieldGenerators

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.EtaleSubringBounds.N
open Set Function PureShimura2.matrixSubring2.P PureShimura2.DerivationTools NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂ eval₂Hom)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents Is)
open extendLie (CompatibleTransport IsEtaleCoordinates ProjectionConclusion)
open PureShimuraBounds2 PureShimuraBounds2.C

section
variable {A B τ : Type} [CommRing A] [CommRing B] {R : ℕ}
theorem injective_eval_subring_iff {S : Subring B} (κ' : A →+* S) (t' : τ → S) {κ : A →+* B} {t : τ → B} (h1 : ∀ a, (κ' a).1 = κ a)
    (h2 : ∀ b, (t' b).1 = t b) : Injective (eval₂Hom κ' t') ↔ Injective (eval₂Hom κ t) := by
  rw [show eval₂Hom κ t = S.subtype.comp (eval₂Hom κ' t') from MvPolynomial.ringHom_ext (by simp [h1]) (by simp [h2])]
  exact (Injective.of_comp_iff Subtype.val_injective _).symm
theorem reindexing_of_injective (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : SubmoduleReindexing R (f ∘ ρ) (f a)) : SubmoduleReindexing R ρ a :=
  h.imp fun P p => ⟨p.1, i (p.2.trans (AlgHom.congr_fun (MvPolynomial.comp_aeval ρ f.toIntAlgHom) P).symm)⟩
theorem mem_closure_of_reindex {ρ : τ → A} {a : A} (h : SubmoduleReindexing R ρ a) : a ∈ Subring.closure (range ρ) := by
  obtain ⟨P, -, rfl⟩ := h
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (Subring.subset_closure (mem_range_self i)) _)
theorem closed_iff_common_zero_locus (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : f a ∈ Subring.closure (range (f ∘ ρ))) :
    a ∈ Subring.closure (range ρ) := by
  rw [range_comp, ← RingHom.map_closure] at h
  obtain ⟨a', p, e⟩ := h
  exact i e ▸ p
end
variable {T : AuxiliaryBounds} {D : Datum2} {o : TorsionExponents T D} {m : T.termModel} {s : normProduct.GradedPairingData} {l : ℕ} {H : Transfer4.WeightedLieData s.N l}
  {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem mem_adjoin_of_coeff_bound {O : Subring AlgNumbers} {R : ℕ} (h : ∀ z, flagWeightsSatisfy R z → z ∈ O) {f : T.R} (p : M.SubFamily m R f) : f ∈ Algebra.adjoin O (range m.z) := by
  obtain ⟨P, p, rfl⟩ := p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun e _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, h _ (p.2 e)⟩ : O)) (prod_mem fun i _ => pow_mem (coord_mem_adjoin2 i) _)
theorem exists_equivariant_basis_change (pt : DomainPointsHaveHermitianLifts) (a : FrameReduction o m H 𝒬 E₀) (u0 : a.u ≠ 0) (e : a.A →+* ℂ) : ∃ g, EquivariantBasisChanges a.P 𝒬 e g := by
  obtain ⟨σ, x, h⟩ := ((pt T m _).1 a.toSubringExtensionData).2.2 u0 e
  obtain ⟨g, p⟩ := (a.fr x _ h).1
  have := equivariant_basis_changes_map p σ.symm.toRingHom
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp e) = e from RingHom.ext fun _ => σ.symm_apply_apply _] at this
  exact ⟨_, this⟩

theorem exists_compatibleTransport_and_boundedArithmeticModel (pt : DomainPointsHaveHermitianLifts) {C₀ C : D.ThetaFamilyData} (hIsBase : Is o 1 C₀ 3 m) {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m)
    (li : normalizationMatrix.IsScaledLinearChange C o m ε) {r : ℕ} (a : Fin r → FrameReduction o m H 𝒬 E₀) (u0 : ∀ i, (a i).u ≠ 0) (hk : ∀ i j, IsBoundedIsogeny (a i) (a j)) {K : extendLie.TriBits}
    (hFinDim6 : FiniteDimensional ℚ K) (j : K →+* AlgNumbers) (hj : ∀ a, (j a).1 = a) (hScaleBound15 : C.ζ 3 ∈ K) {ξ : 𝓞 K} {d₀ N₀ N' R₀ : ℕ}
    {ϑ : Fin 2 → AlgNumbers} (d0 : 0 < d₀) (n0 : 0 < N₀) (v1 : d₀ ∣ N₀) (v2 : 2 ∣ N₀) (v3 : (killingMatrix2 s.L ℤ).det.natAbs ∣ N₀) (hScaleEq22 : N' ∣ N₀)
    (t0 : ϑ 0 = j ξ) (t1 : ϑ 1 = (d₀ : AlgNumbers)⁻¹) (cs : ∀ i, ↑(a i).cs = range ϑ) {O : Subring AlgNumbers} (hO : O = .closure (range ϑ))
    (hNormSmul : ∀ b : 𝓞 K, j b ∈ O) (cast_val_of_dvd : ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ i, b i ∈ Algebra.adjoin O (range m.z)) ∧
      m.generatorMonomial c ^ k = ∑ i, b i * (a i).u) (ρ : ∀ i, Fin 2 ⊕ Option m.κ → (a i).A)
    (r1 : ∀ i, T.φ (ρ i (.inl 0)) = T.ι (algebraMap AlgNumbers T.R (ϑ 0)))
    (r2 : ∀ i l, T.φ (ρ i (.inr (some l))) = T.ι (m.z l) / T.ι (m.z ((a i).I 0))) (hKey10 : T.k ≤ R₀) (hXiMem4 : BoundedRepresentation R₀ ξ)
    (map_log_jacobian_det : ∀ i, IsJacobsonRing (a i).A)
    (st : ∀ i (N : ℕ), 0 < N → IsEtaleCoordinates (algebraMap (a i).A (Localization.Away (N : (a i).A)) ∘ (a i).P.t) →
      (∀ e : (a i).A →+* ℂ, ∃ g, EquivariantBasisChanges (a i).P 𝒬 e g) → IsEtaleCoordinates (algebraMap (a i).A (Localization.Away (N' : (a i).A)) ∘ (a i).P.t) ∧
        frobeniusFixedEtaleLifts N₀ (a i).P 𝒬 ∧ boundedEtaleLifts N₀ R₀ (ρ i) (a i).P 𝒬) :
    ∃ (W : CompatibleTransport D C s K) (ψ : W.F ≃+* T.F), boundedArithmeticModel R₀ W ∧ extendLie.Compat o m ε W ψ ∧ ∀ G : W.FieldOfDefinition H N₀ → W.FieldOfDefinition H N₀, ProjectionConclusion (G · |>.fin) ∧
      ProjectionConclusion (G · |>.gen) ∧ ProjectionConclusion (G · |>.cast_val_of_dvd) ∧ ProjectionConclusion (G · |>.intervalProjection2) ∧ ProjectionConclusion (G · |>.bounded_of_bounded_mul) ∧ ProjectionConclusion (G · |>.fr) ∧ ProjectionConclusion (G · |>.arithmetic_action_preserves_curve) ∧ ProjectionConclusion (G · |>.hk) := by
  classical
  have va := discrete_value_height_bounds_holds
  choose δ hδ using fun i => dehomogenize11 (m.hOneLeZ2 i)
  obtain ⟨c1, c2⟩ := ratIndicator O is li
  have hCoeffMem : ∀ i, ∀ c ∈ (a i).cs, c ∈ O := fun i c p => hO.ge (Subring.subset_closure ((cs i).le p))
  have hBasis := fun j => (mem_closure_and_place_divides (a j).toSubringExtensionData (hCoeffMem j)).1
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) AlgNumbers), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (mem_closure_and_place_divides (a j).toSubringExtensionData (hCoeffMem j)).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, hUWitness⟩ := d1
    obtain ⟨k', u', hNewUCondition, u4⟩ := placeDividesInt.abelianProd fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p', p, e⟩ := exists_homogeneous_cofactor ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (AuxiliaryBounds.degree_mul4 (m.hOneLeZ2 _)
      fun t x => by simp [fun i => homogeneous_iff.1 (m.hOneLeZ2 i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (hBasis j)
      ⟨k + k', _, mul_mem u1 hNewUCondition, by rw [pow_add, hUWitness, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p', p, by simpa using e⟩
  choose A hA k d Q countable4 hQ eisensteinFour using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) AlgNumbers), (∀ j e, (b j).coeff e ∈ O) ∧ (q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1)) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, b1, b2⟩ := cast_val_of_dvd c p
      exact (exists_power_coeff_combination ε hBasis b1 b2 (prod_mem fun _ _ => coord_mem_adjoin2 _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, 0, fun _ _ => zero_mem O, (absurd · h)⟩
  choose M b finalCost hb using V
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have hMultipleLift : ∀ N, d₀ ∣ N → ∀ c ∈ range ϑ, ∃ b, κ b = N * c := by
    rintro _ ⟨N, rfl⟩
    exact forall_mem_range.2 (Fin.forall_fin_two.2 ⟨⟨(d₀ * N : ℕ) * ξ, by rw [map_mul, map_natCast, t0]; rfl⟩, N, by
      rw [map_natCast, t1, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), one_mul]⟩)
  have hRing := fun i N hPos13 (v : d₀ ∣ N) => ring1 (a i).toSubringExtensionData (hδ _) κ hγ hPos13 (fun q p => hMultipleLift N v q ((cs i).le p)) rfl
  have hw : ∀ i l, levelProduct (a i).toSubringExtensionData (δ ((a i).I 0)) (κ ∘ γ) l ∈ (a i).A := fun i => by
    have t := Subring.closure_le.1 (algebra_eq_closure_inv (a i).toSubringExtensionData (hδ _)).ge
    rintro (l | _ | l)
    exacts [(Subring.closure_le (t := (a i).A.comap (algebraMap AlgNumbers T.F))).2 (fun c p => t (.inr (.inl ⟨c, (cs i).ge p, rfl⟩)))
      (hO.le (hNormSmul (γ l))), t (.inl rfl), t (.inr (.inr ⟨l, rfl⟩))]
  have hCellBound3 := fun i N hPos13 (v : d₀ ∣ N) => isLocalization_away_inv_natCast hPos13 (hRing i N hPos13 v).2.1 (hw i)
  have ch := fun i => (((va T).2.2 m _).2 (a i).tocomplementDigitSum).1
  have hPointCompatibility := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((hRing i d₀ d0 dvd_rfl).2.1 ((hPointCompatibility i e).1 ▸ ((a i).P.t e).2)) ((hRing i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => exists_level_etale_evaluation (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap AlgNumbers T.F), derivation_algebraic_number_zero]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap AlgNumbers T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => exists_level_etale_evaluation (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (exists_denominator_to_integers K)
    _ _ _ (hx i) (fun e c => derivation_algebraic_number_zero (algebraMap AlgNumbers T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  have hInjective : ∀ i, Injective (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers T.F).comp κ) (a i).t) := fun i =>
    have p := hRing i _ (mul_pos d0 (d2 i)) (dvd_mul_right _ _)
    (injective_eval_subring_iff (((algebraMap AlgNumbers T.F).comp κ).codRestrict _ p.1) (Subring.inclusion p.2.1 ∘ (a i).P.t) (fun _ => rfl)
      fun e => (hPointCompatibility i e).1).1 (injective_of_etale (e2 i _ (mul_pos d0 (d2 i)) (dvd_mul_left _ _) _ _ (fun _ => rfl) fun e => (hPointCompatibility i e).1))
  replace st := fun i => st i _ (mul_pos d0 (d1 i)) (by
      let := (Subring.inclusion (hRing i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)).2.1).toAlgebra
      have := hCellBound3 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)
      exact bounded_inputs_of_away_dvd (B := CellAssignment (levelProduct (a i).toSubringExtensionData (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i)) (dvd_refl (d₀ * d₁ i))
        (e1 i _ (mul_pos d0 (d1 i)) (dvd_mul_left _ _) _ _ (fun z => (map_intCast (Subring.subtype (CellAssignment (levelProduct (a i).toSubringExtensionData
          (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i))) z).trans
          (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (hPointCompatibility i e).1)) (exists_equivariant_basis_change pt (a i) (u0 i))
  clear e1 e2
  have hDet18 : ∀ (S : Type) [CommRing S], (killingMatrix2 s.L S).det = ((killingMatrix2 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 s.L ℤ)).symm
  obtain ⟨a₀, hE⟩ := exists_uniform_den_pow κ (hMultipleLift N₀ v1) (E := ⋃ i, ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs)) (Set.toFinite _) (by
    have : ∀ P : MvPolynomial (Fin (C.r 3)) AlgNumbers, (∀ e, P.coeff e ∈ O) → (P.coeffs : Set AlgNumbers) ⊆ Subring.closure (range ϑ) :=
      fun P h z p => by obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p; exact hO.le (h e)
    exact iUnion_subset fun i => union_subset (this _ (countable4 i)) (iUnion_subset fun q => this _ (finalCost q i)))
  obtain ⟨N₂, hN⟩ : ∃ N₂, N₂ = N₀ ^ (a₀ + 1) := ⟨_, rfl⟩
  rw [← hN] at hE
  have hCoeffSubsetTransfer : ∀ (P : MvPolynomial (Fin (C.r 3)) AlgNumbers) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set AlgNumbers) →
      ∃ P', MvPolynomial.map κ P' = .C (N₂ : AlgNumbers) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact hE _ (mem_iUnion.2 ⟨i, h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q))⟩)
  choose Q' hQ' using fun i => hCoeffSubsetTransfer (Q i) i subset_union_left
  choose b' hb' using fun q i => hCoeffSubsetTransfer (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set AlgNumbers)) q).trans subset_union_right)
  choose L ev hL lift2 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.mem_const_range_iff _).2 ⟨1, _, _, AuxiliaryBounds.homogeneous_rho (g := g⁻¹) (m.hOneLeZ2 (ε.symm l)), T.hNeZeroUnit.2, rfl⟩
  choose c hc1 hCoeffLe13 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => hRing i N₀ n0 v1
  let fieldAction : T.G → T.F ≃ₐ[AlgNumbers] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap AlgNumbers T.F q) = _ from phi_algebraicConstants q, ext_iota]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surjective_of_translation_hom va (hπ g)⟩
  let W : CompatibleTransport D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => fieldAction (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap AlgNumbers T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => CellAssignment (levelProduct (a i).toSubringExtensionData (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => upper_companion _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have hInvFunLeftInverse := leftInverse_invFun o.inj.1
  have hProjectionValIff : ∀ x f z, W.consistentBlockSum (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (pr_mem3 o x)).1.symm
    exact (and_iff_right (pr_mem3 o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ val_smul_of_val t⁻¹ h, val_smul_of_val t⟩))
  have hOneLeZ2 : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, hInvFunLeftInverse]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [hOneLeZ2, hOneLeZ2, div_div_div_cancel_right₀ (embedding_ne_zero T.hNeZeroUnit.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.hOneLeZ2 _), pow_one]))
  have hEvalEqDeltaAeval : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have hAeval : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₂ * (a i).u ^ (k i + 1) := fun i => by
    rw [← eisensteinFour]; simp [W, hQ', mul_left_comm]
  have hWEq : ∀ i, W.h (W.i i) i 1 = N₂ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (hEvalEqDeltaAeval _ _).trans (by
    rw [hAeval, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => eval_ne_zero_of_values _ (hδ _) (u0 i) fun f p =>
    ⟨_, (hProjectionValIff x f _).1 ⟨pr_mem3 o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((hProjectionValIff x f _).2 (val_bot4
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((hProjectionValIff x _ _).2 (val_algebraMap_self ⊥ x q)).2.1⟩
  have hRestrictionCondition : ∀ i x (e : W.S i →+* ℂ), W.CoordinateFamily (o.pr x) e → (a i).FieldInequalityAt x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => val_unique (val_bot4 (p.2 f)) ((hProjectionValIff x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => natCast_isUnit_in_closure (levelProduct (a i).toSubringExtensionData (δ ((a i).I 0)) (κ ∘ γ)) n0
  have hPolynomialCondition : ∀ i, (W.P i).withinBounds := fun i => pushforward_chart_valid (a i).ok.1 (fun e f => Subtype.ext ((hPointCompatibility i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have hRingConditions : ∀ i, UniformResiduesBelowDepth s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((hDet18 _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have hPProp : ∀ i, extendLie.IsEtaleCoordinates (W.P i).t := fun i => by
    let := (Subring.inclusion (R i).2.1).toAlgebra
    have := hCellBound3 i N₀ n0 v1
    exact bounded_inputs_of_away_dvd (B' := CellAssignment (levelProduct (a i).toSubringExtensionData (δ ((a i).I 0)) (κ ∘ γ)) N₀) hScaleEq22 (st i).1
  have hModelCompatibility : extendLie.Compat o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, phi_algebraicConstants, hProjectionValIff,
    fun g f => (congrArg (fun g => T.φ (π g f)) (hInvFunLeftInverse g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (hInvFunLeftInverse g)).trans (by rw [hζ, div_mul_cancel₀ _ (embedding_ne_zero T.hNeZeroUnit.1)])⟩
  have hUHomogeneous : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have wz : ∀ i l, T.φ (W.f (W.i i) l) = T.ι (m.z (ε.symm l)) / T.ι (m.z ((a i).I 0)) := fun i l => by
    rw [wf, show W.i i = ε _ from rfl, ε.symm_apply_apply]
    exact (hδ _ _ _ (m.hOneLeZ2 _)).trans (by rw [pow_one])
  have hW : boundedArithmeticModel R₀ W := ⟨hKey10, ξ, hXiMem4, fun i => ⟨fun e => ⟨ε ((a i).I (e.cast (a i).hn).succ), T.φ.injective ((wz i _).trans (by
      rw [ε.symm_apply_apply]; exact ((congrArg T.φ (hPointCompatibility i e).1).trans ((a i).ht e).1).symm))⟩,
    (Subring.inclusion (R i).2.1 ∘ ρ i) ∘ fun o => o.elim (.inl 0) fun l => .inr (some (ε.symm l)), by
      rintro (_ | l)
      exacts [T.φ.injective ((r1 i).trans (by rw [t0]; exact (phi_algebraicConstants _).symm)), T.φ.injective ((r2 i _).trans (wz i l).symm)],
    bounded_etale_lifts_reindex _ (by
      let := (Subring.inclusion (R i).2.1).toAlgebra
      have := hCellBound3 i N₀ n0 v1
      have := map_log_jacobian_det i
      exact EffectiveBounds2.jacobson_etale_lifts_localize R₀ N₀ s _ _ (CellAssignment (levelProduct (a i).toSubringExtensionData (δ ((a i).I 0)) (κ ∘ γ)) N₀) (ρ i) (a i).P (W.P i) 𝒬
        ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun e => ⟨rfl, rfl, fun f => Subtype.ext ((hPointCompatibility i e).2 f).symm⟩⟩ (st i).2.2)⟩⟩
  refine ⟨W, .refl _, hW, hModelCompatibility, fun _ =>
    ⟨⟨hFinDim6, hScaleBound15, n0, fun f q e => congrArg (algebraMap AlgNumbers T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, hUHomogeneous i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨(a₀ + 1) * 2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨hPProp i, hPolynomialCondition i, hRingConditions i, fun _ _ => rfl, fun κ' h => eval_hom_etale_of_injective κ' (hPProp i)
        ((injective_eval_subring_iff κ' _ h fun e => (hPointCompatibility i e).1).2 (hInjective i))⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h hCellBound3 hBaseIndicator => ?_, fun i i' d α h => ?_⟩⟩
  · rw [hWEq, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp, hN]
    exact ((R i).2.2.2.2 _ (u0 i)).trans (subring_closure_inv_pow_eq n0 _ _ a₀)
  · rw [hWEq]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hN.trans_ne (pow_ne_zero _ n0.ne'))) (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (embedding_ne_zero (u0 i)) (pow_ne_zero _ (embedding_ne_zero ((EtaleSubringBounds.mem_closure_and_place_divides (a i).toSubringExtensionData).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    rw [pow_mul, ← Nat.cast_pow, ← hN]
    simp only [hEvalEqDeltaAeval, map_mul, hAeval, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := (st i).2.1 p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 z))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, hStep16, hPushConclusion⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, equivariant_basis_change_pushforward_iff.2 (p2 ▸ equivariant_basis_changes_map h2 ψ), hStep16, hPushConclusion⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, hFrameCondition, -⟩ := (a i).fr x _ (hRestrictionCondition i x e h)
    refine ⟨f1.imp fun _ => equivariant_basis_change_pushforward_iff.2, fun g q => (f2 g (equivariant_basis_change_pushforward_iff.1 q).1).imp_right (· (equivariant_basis_change_pushforward_iff.1 q)), fun β q => ?_⟩
    have t : ∀ (β : IntGL D.n) y, normProduct.translateWitt (D := D) (D' := D) (normProduct.queryKey β.1) y = act2 β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.level2 3, D.Hom D (normProduct.queryKey β.1) := fun β q => ⟨PureShimura2.L.cast_matrix_intertwines_ad (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (PureShimura2.L.cast_integral_matrix_inv_products β).2, (PureShimura2.L.cast_integral_matrix_inv_products β).1, by simp⟩
    have := hFrameCondition g ((hIsBase.level2 g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).arithmetic_action_preserves_curve x w (hRestrictionCondition i x _ h).1 hCellBound3 hBaseIndicator
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.CoordinateFamily (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨pr_mem3 o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, hStep16⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      val_unique ((hRestrictionCondition i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (hCellBound3.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (hStep16 u v).congr_deriv
      (congrArg (fun M : SquareMatrix s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          val_unique ((hProjectionValIff _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (val_algebraMap_self ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = fieldAction g from congrArg fieldAction (hInvFunLeftInverse g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (hInvFunLeftInverse g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (fieldAction g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).projection_relation, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (fieldAction g).symm ((a i).d e (fieldAction g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (fieldAction g).symm ((a i).d e (fieldAction g z))) (hPointCompatibility i' t).1) ((fieldAction g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (hCoeffLe13 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (hProjectionValIff _ _ _).2 (h.1 u v), h.2⟩

open LatticeExpressionJoinBound (up self_le_ground exists_model_with_given_periods large_growth_iterate tensor_pow_iterate_le_growth height_bound_map abs_int_le_height height_bound_det matrix_height_bound_killing b2) in
theorem assembled_bound_of_inputs {F : ℕ → ℕ} (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (pt : DomainPointsHaveHermitianLifts) (vb : boundedFrameReductionCover F) (binaryEquiv : boundedNumberFieldGenerators F) (hRecBound : uniformFactorialLocalization F) (sl : effectiveEtaleChartLifting F) : effectiveArithmeticModelExistence (hxPolar F) :=
    fun T D o C₀ m hIsBase C ε R s l H ν 𝒬 E₀ is li scaleChain sh auxHyp al => by
  classical
  have b : ScaleAtLeast65536 R := scaleChain.2.1.1.1
  obtain ⟨ξ, d₀, d0, d1, hNormSmul, el, cl, hXiSpec⟩ := binaryEquiv (F R) (exists_model_with_given_periods g b)
  have hScaleBound15 : C.ζ 3 ∈ M.boundedAlgField (F R) := IntermediateField.subset_adjoin _ _ (AlgebraicHeight.alg_bound_mono al (self_le_ground g R))
  obtain ⟨R₂, e2⟩ : ∃ x, F (F R) = x := ⟨_, rfl⟩
  obtain ⟨R₃, hR3⟩ : ∃ x, F R₂ = x := ⟨_, rfl⟩
  obtain ⟨R₄, hR4⟩ : ∃ x, F R₃ = x := ⟨_, rfl⟩
  obtain ⟨R₅, hR5⟩ : ∃ x, F R₄ = x := ⟨_, rfl⟩
  have l1 := self_le_ground g R
  have hValE2 := (self_le_ground g _).trans_eq e2
  have hValDual := (self_le_ground g _).trans_eq hR3
  have hValProj := (self_le_ground g _).trans_eq hR4
  have hValCentral := (self_le_ground g _).trans_eq hR5
  have hFactLe : R₅.factorial ≤ F R₅ := (AlgebraicHeight.factorial_le_tensorPow _).trans (tensor_pow_iterate_le_growth g (b.trans (by omega)) (k := 1))
  have hFFLe : F (F R₅) ≤ hxPolar F R := by rw [← hR5, ← hR4, ← hR3, ← e2]; exact LatticeExpressionJoinBound.up g R 7 99
  have hValLast := self_le_ground g R₅
  have hValFR := self_le_ground g (F R₅)
  have hDet18 : |(killingMatrix2 s.L ℤ).det| ≤ R₄ := by
    rw [← hR4, ← hR3, ← e2]
    exact abs_int_le_height (height_bound_det g (large_growth_iterate g b 3) (((Fintype.card_fin _).trans_le sh.sz.1.1).trans (LatticeExpressionJoinBound.up g R 0 3)) (matrix_height_bound_killing g ⟨b, sh.sz.1⟩))
  have hDetPos := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det (R := ℚ) (killingMatrix2 s.L ℤ)).trans_ne (sh.standard_statement.1 ▸ sh.standard_statement.2.1.killingMatrix2)))
  have hTwoLeR : 2 ≤ R := b2 b
  rw [e2] at d1 hNormSmul el hXiSpec
  refine ⟨F R, by omega, R₅.factorial, by omega, l1, R₅.factorial_pos, Nat.factorial_dvd_factorial (by omega), ?_⟩
  have hFinDim6 : FiniteDimensional ℚ (M.boundedAlgField (F R)) := (congrArg (fun E : extendLie.TriBits => FiniteDimensional ℚ E) hNormSmul.2).mpr
    (IntermediateField.adjoin.finiteDimensional (map_isIntegral_int (algebraMap (M.boundedAlgField (F R)) ℂ) (RingOfIntegers.isIntegral_coe ξ)).tower_top)
  obtain ⟨j, hj⟩ : ∃ j : (M.boundedAlgField (F R)) →+* AlgNumbers, ∀ a, (j a).1 = a :=
    ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ (M.boundedAlgField (F R)))).toRingHom, fun _ => rfl⟩
  have hMapPair2 : algebraMap AlgNumbers ℂ ∘ ![j ξ, (d₀ : AlgNumbers)⁻¹] = ![((ξ : (M.boundedAlgField (F R))) : ℂ), (d₀ : ℂ)⁻¹] :=
    funext (Fin.forall_fin_two.2 ⟨hj _, (map_inv₀ (algebraMap AlgNumbers ℂ) _).trans (congrArg _ (map_natCast _ d₀))⟩)
  have hImpl : ∀ z : AlgNumbers, flagWeightsSatisfy (F R) z → SubmoduleReindexing R₂ ![j ξ, (d₀ : AlgNumbers)⁻¹] z := fun z h =>
    reindexing_of_injective (algebraMap AlgNumbers ℂ) (RingHom.injective _) (by rw [hMapPair2]; exact el _ (height_bound_map _ h))
  obtain ⟨r, a, -, hk, cast_val_of_dvd, pd⟩ := vb T D o C₀ m hIsBase R s l H ν 𝒬 E₀ R₂ _ scaleChain sh auxHyp hValE2 (Fin.forall_fin_two.2
    ⟨height_bound_map (j.comp (algebraMap (𝓞 (M.boundedAlgField (F R))) (M.boundedAlgField (F R)))) hNormSmul.1, AlgebraicHeight.bounded_inv (by
      simpa using AlgebraicHeight.of_int_cast_abs_le (K := AlgNumbers) (c := d₀) (R := R₂) (by simpa using d1) (by omega))⟩) hImpl
  choose cs ρ pd r1 r2 using pd
  rw [hR3] at pd
  let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
  obtain ⟨W, ψ, h1, h2, h3⟩ := exists_compatibleTransport_and_boundedArithmeticModel pt hIsBase is li (fun j => a (e j)) (fun j => (e j).2) (fun _ _ => hk _ _) hFinDim6 j hj hScaleBound15
    (N' := R₄.factorial) (R₀ := hxPolar F R) (ϑ := ![j ξ, (d₀ : AlgNumbers)⁻¹]) d0 R₅.factorial_pos (Nat.dvd_factorial d0 (by omega))
    (Nat.dvd_factorial two_pos (by omega)) (Nat.dvd_factorial hDetPos ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le hDet18)).trans hValCentral))
    (Nat.factorial_dvd_factorial hValCentral) rfl rfl (fun i => cs _) rfl (fun c => closed_iff_common_zero_locus (algebraMap AlgNumbers ℂ) (RingHom.injective _) (by
      rw [hMapPair2, show algebraMap AlgNumbers ℂ (j c) = _ from hj _]
      refine Subring.closure_mono ?_ (cl c)
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])) (fun c p => by
      obtain ⟨k, b, b1, b2⟩ := cast_val_of_dvd c p
      exact ⟨k, fun j => b (e j), fun j => mem_adjoin_of_coeff_bound (fun z h => mem_closure_of_reindex (hImpl z h)) (b1 _), b2.trans (Fintype.sum_of_injective
        (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _
          (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩)) fun _ => rfl).symm⟩) (fun i => ρ (e i)) (fun i => r1 _ 0) (fun i => r2 _)
    (scaleChain.2.1.1.2.2.2.2.1.trans (by omega)) ⟨AlgebraicHeight.alg_bound_mono hNormSmul.1 (by omega), hNormSmul.2⟩ (fun i => EffectiveBounds2.base_scale_input (pd _).1) fun i N hPos13 hDvd iso => by
      have e1 := hRecBound R₃ _ _ (ρ (e i)) (b.trans (by omega)) (pd _).1 _ _ N (fun b => ((pd _).2.1 b).1) hPos13 hDvd
      rw [hR4] at e1
      have := sl R₄ _ _ (ρ (e i)) (b.trans (by omega)) (is_int_poly_family_mono hValProj (pd _).1) s l H ν 𝒬 _ (bounded_graded_lie_data_mono (by omega) sh) (a (e i)).ok.1
        (bounded_chart_presentation_mono hValProj (pd _)) iso e1 _ R₅.factorial_pos (by rw [hR5])
      exact ⟨e1, this.1, bounded_etale_lifts_mono ((g.mono hFactLe).trans hFFLe) this.2⟩
  exact ⟨W, ψ, h1, h2, fun p v hp n => hXiSpec p hp (not_le.1 fun h => n (hp.dvd_factorial.2 (by omega))) v.V v.lt, h3⟩

end PureShimura2.matrixSubring2.EtaleSubringBounds.N
