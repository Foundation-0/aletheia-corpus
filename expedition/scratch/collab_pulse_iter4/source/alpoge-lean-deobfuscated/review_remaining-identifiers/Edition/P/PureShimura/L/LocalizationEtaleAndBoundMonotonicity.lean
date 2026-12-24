/- Reading edition
Shows uniform powers of N clear denominators, étale maps from domains are injective,
polynomial rings stay integrally closed, and several bounded-data predicates are monotone
in the size parameter.
-/

import P.PureShimura.A.AckermannBoundAssembly
import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.EtaleSubringBounds.N
open Set Function PureShimura2.matrixSubring2.P PureShimura2.DerivationTools
open MvPolynomial (aeval X eval₂Hom)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents Is)
open Algebra (adjoin)
open extendLie (IsEtaleCoordinates)

section
variable {F A B B' ι τ : Type} [CommRing A] [CommRing B] [CommRing B'] {N N' n : ℕ}
theorem den (κ : A →+* B) {s : Set B} (h : ∀ c ∈ s, ∃ b, κ b = N * c) {c : B} (p : c ∈ Subring.closure s) :
    ∃ a, ∀ a' ≥ a, ∃ b, κ b = N ^ a' * c := by
  suffices ∃ a b, κ b = N ^ a * c by
    obtain ⟨a, b, e⟩ := this
    refine ⟨a, fun a' l => ⟨N ^ (a' - a) * b, ?_⟩⟩
    rw [map_mul, map_pow, map_natCast, e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel l]
  induction p using Subring.closure_induction with
  | mem x hx => exact ⟨1, by simpa using h x hx⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ p q =>
    obtain ⟨a, b, e⟩ := p
    obtain ⟨a', b', e'⟩ := q
    exact ⟨a + a', N ^ a' * b + N ^ a * b', by simp only [map_add, map_mul, map_pow, map_natCast, e, e']; ring⟩
  | neg x _ p => obtain ⟨a, b, e⟩ := p; exact ⟨a, -b, by rw [map_neg, e, mul_neg]⟩
  | mul x y _ _ p q =>
    obtain ⟨a, b, e⟩ := p
    obtain ⟨a', b', e'⟩ := q
    exact ⟨a + a', b * b', by rw [map_mul, e, e']; ring⟩
theorem exists_uniform_den_pow (κ : A →+* B) {s E : Set B} (h : ∀ c ∈ s, ∃ b, κ b = N * c) (f : E.Finite) (p : E ⊆ Subring.closure s) :
    ∃ a, ∀ c ∈ E, ∃ b, κ b = (N ^ (a + 1) : ℕ) * c := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all_finite f).2 fun c q =>
    Filter.eventually_atTop.2 (den κ h (p q)))
  exact ⟨a, fun c q => by rw [Nat.cast_pow]; exact ha _ (Nat.le_succ a) c q⟩
theorem bounded_inputs_of_away_dvd [Algebra A B] [Algebra A B'] [IsLocalization.Away (N : A) B] [IsLocalization.Away (N' : A) B'] (d : N ∣ N')
    {t : Fin n → A} (h : IsEtaleCoordinates (algebraMap A B ∘ t)) : IsEtaleCoordinates (algebraMap A B' ∘ t) := by
  have u : IsUnit (algebraMap A B' N) :=
    isUnit_of_dvd_unit (map_dvd _ (Nat.cast_dvd_cast d)) (IsLocalization.Away.algebraMap_isUnit (N' : A))
  let := (IsLocalization.Away.lift (S := B) (N : A) u).toAlgebra
  have e : ∀ a, algebraMap B B' (algebraMap A B a) = algebraMap A B' a := IsLocalization.Away.lift_eq (N : A) u
  have := IsScalarTower.of_algebraMap_eq fun a => (e a).symm
  have : Algebra.Etale A B := .of_isLocalizationAway (N : A)
  have : Algebra.Etale A B' := .of_isLocalizationAway (N' : A)
  have := RingHom.Etale.stableUnderComposition _ _ h (RingHom.etale_algebraMap.2 (Algebra.Etale.of_restrictScalars A B B'))
  rwa [show (algebraMap B B').comp (eval₂Hom (Int.castRingHom B) (algebraMap A B ∘ t)) =
    eval₂Hom (Int.castRingHom B') (algebraMap A B' ∘ t) from MvPolynomial.ringHom_ext (by simp) (by simp [e])] at this
theorem injective_of_etale [IsDomain A] [Nontrivial B] {φ : A →+* B} (h : φ.Etale) : Injective φ := by
  let := φ.toAlgebra
  have : Algebra.Etale A B := h
  refine (injective_iff_map_eq_zero φ).2 fun a e => by_contra fun z => one_ne_zero
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (mem_nonZeroDivisors_of_ne_zero z) (a₁ := 1) (a₂ := 0) ?_)
  change φ a * 1 = φ a * 0
  rw [e, zero_mul, zero_mul]
theorem hMem01 [IsDomain A] [IsIntegrallyClosed A] : ∀ n, IsIntegrallyClosed (MvPolynomial (Fin n) A)
  | 0 => .of_equiv (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
  | n + 1 => have := hMem01 n; .of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv
theorem eval_hom_etale_of_injective [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [IsDomain B] (κ : A →+* B) {t : Fin n → B} (h : IsEtaleCoordinates t)
    (i : Injective (eval₂Hom κ t)) : (eval₂Hom κ t).Etale := by
  let := (eval₂Hom κ t).toAlgebra
  let := (eval₂Hom (Int.castRingHom B) t).toAlgebra
  let := (MvPolynomial.map (σ := Fin n) (Int.castRingHom A)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B := .of_algebraMap_eq'
    (show eval₂Hom (Int.castRingHom B) t = (eval₂Hom κ t).comp (MvPolynomial.map (Int.castRingHom A)) from
      MvPolynomial.ringHom_ext (by simp) (by simp))
  have : Algebra.Etale (MvPolynomial (Fin n) ℤ) B := h
  have : FaithfulSMul (MvPolynomial (Fin n) A) B := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  have := Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B
  have := Algebra.FinitePresentation.of_finiteType.1
    (Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B)
  have := hMem01 (A := A) n
  exact (etale_of_formallyUnramified : Algebra.Etale (MvPolynomial (Fin n) A) B)
variable [Field F] [CharZero F]
theorem isLocalization_away_inv_natCast {S : Subring F} {w : ι → F} (hPos13 : 0 < N) (le : S ≤ CellAssignment w N) (hw : ∀ i, w i ∈ S) :
    @IsLocalization.Away _ _ (N : S) (CellAssignment w N) _ (Subring.inclusion le).toAlgebra := by
  let := (Subring.inclusion le).toAlgebra
  refine .mk _ (by rw [map_natCast]; exact natCast_isUnit_in_closure w hPos13) (fun s => ?_) fun a b e =>
    ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
  obtain ⟨a, h⟩ := den (N := N) S.subtype (s := insert (N : F)⁻¹ (range w)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨1, (mul_inv_cancel₀ (Nat.cast_ne_zero.2 hPos13.ne')).symm⟩, ⟨N * ⟨_, hw i⟩, rfl⟩]) s.2
  obtain ⟨b, e⟩ := h a le_rfl
  exact ⟨a, b, Subtype.ext ((mul_comm _ _).trans e.symm)⟩
theorem subring_closure_inv_pow_eq (hPos13 : 0 < N) (s : Set F) (x : F) (a : ℕ) : Subring.closure (s ∪ {(N : F)⁻¹, (N * x)⁻¹}) =
    Subring.closure (s ∪ {(N : F)⁻¹, ((N ^ (a + 1) : ℕ) * x)⁻¹}) := by
  have n0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  have k : ∀ {y z : F}, (∀ S : Subring F, (N : F)⁻¹ ∈ S → z ∈ S → y ∈ S) →
      Subring.closure (s ∪ {(N : F)⁻¹, y}) ≤ Subring.closure (s ∪ {(N : F)⁻¹, z}) := fun h => Subring.closure_le.2 (by
    rintro _ (p | rfl | rfl)
    exacts [Subring.subset_closure (.inl p), Subring.subset_closure (.inr (.inl rfl)),
      h _ (Subring.subset_closure (.inr (.inl rfl))) (Subring.subset_closure (.inr (.inr rfl)))])
  refine le_antisymm (k fun S _ q => ?_) (k fun S p q => ?_)
  · refine (congrArg (· ∈ S) ?_).mp (mul_mem (pow_mem (natCast_mem S N) a) q)
    rw [Nat.cast_pow, pow_succ, mul_assoc, mul_inv (_ ^ a), mul_inv_cancel_left₀ (pow_ne_zero a n0)]
  · refine (congrArg (· ∈ S) ?_).mp (mul_mem (pow_mem p a) q)
    rw [Nat.cast_pow, pow_succ, mul_assoc, mul_inv (_ ^ a), inv_pow]
end

section
open PureShimuraBounds2 PureShimuraBounds2.C
variable {σ σ' B : Type} [CommRing B] {ρ : σ → B} {R R' N : ℕ} {s : normProduct.GradedPairingData} {P : isChartPlace B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
theorem bounded_etale_lifts_reindex (e : σ' → σ) (h : boundedEtaleLifts N R ρ P 𝒬) : boundedEtaleLifts N R (ρ ∘ e) P 𝒬 := fun 𝔪 a b =>
  let ⟨U, one_le_I_two, alpha_add_three_le_two_pow_I_two, ι, g, n, υ, q, h1, h2, h3, h4, h5, h6, h7, hKernel8⟩ := h 𝔪 a b
  ⟨U, one_le_I_two, alpha_add_three_le_two_pow_I_two, ι, g, n, υ, q, h1, h2, h3, h4, h5, h6, fun i => h7 (e i), hKernel8⟩
variable (l : R ≤ R')
include l
theorem sizeAtMost_mono3 {Q : MvPolynomial σ ℤ} (h : SizeAtMost2 R Q) : SizeAtMost2 R' Q := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem submoduleReindexing_mono {a : B} (h : SubmoduleReindexing R ρ a) : SubmoduleReindexing R' ρ a := h.imp fun _ h => ⟨sizeAtMost_mono3 l h.1, h.2⟩
theorem is_int_poly_family_mono [Fintype σ] (h : BoundedGeneratingFamily R ρ) : BoundedGeneratingFamily R' ρ := ⟨h.1.trans l, h.2.1, fun w a w' a' e => h.2.2 w a w' a' fun P Q p q =>
  e P Q (AlgebraicHeight.permutation_expansion_mono p l) (AlgebraicHeight.permutation_expansion_mono q l)⟩
theorem bounded_chart_presentation_mono [Fintype σ] (h : boundedChartPresentation R ρ P 𝒬) : boundedChartPresentation R' ρ P 𝒬 := ⟨is_int_poly_family_mono l h.1, fun b => ⟨submoduleReindexing_mono l (h.2.1 b).1, fun i => submoduleReindexing_mono l ((h.2.1 b).2.1 i),
    fun i => ⟨submoduleReindexing_mono l ((h.2.1 b).2.2 i).1, fun j => submoduleReindexing_mono l (((h.2.1 b).2.2 i).2 j)⟩⟩,
  fun i => ⟨submoduleReindexing_mono l (h.2.2.1 i).1, fun j k => submoduleReindexing_mono l ((h.2.2.1 i).2 j k)⟩,
  fun Q q => ⟨(h.2.2.2 Q q).1.trans l, fun e => submoduleReindexing_mono l ((h.2.2.2 Q q).2 e)⟩⟩
theorem bounded_etale_lifts_mono (h : boundedEtaleLifts N R ρ P 𝒬) : boundedEtaleLifts N R' ρ P 𝒬 := fun 𝔪 a b =>
  let ⟨U, one_le_I_two, alpha_add_three_le_two_pow_I_two, ι, g, n, υ, q, h1, h2, h3, h4, h5, h6, h7, hKernel8⟩ := h 𝔪 a b
  ⟨U, one_le_I_two, alpha_add_three_le_two_pow_I_two, ι, g, n, υ, q, h1, h2, h3, h4, h5, is_int_poly_family_mono l h6, fun i => submoduleReindexing_mono l (h7 i), fun b d a p q =>
    ⟨fun i => submoduleReindexing_mono l ((hKernel8 b d a p q).1 i), fun i => submoduleReindexing_mono l ((hKernel8 b d a p q).2 i)⟩⟩
theorem bounded_graded_lie_data_mono {k : ℕ} {H : Transfer4.WeightedLieData s.N k} {μ} (h : BoundedGradedLieData R s H μ 𝒬) : BoundedGradedLieData R' s H μ 𝒬 :=
  have l' := Int.ofNat_le.2 l
  ⟨h.toTaggedSlotIndex, ⟨⟨h.sz.1.1.trans l, fun i j k => (h.sz.1.2 i j k).trans l'⟩, h.sz.2.1.trans l, fun i a => (h.sz.2.2.1 i a).trans l',
    fun a => (h.sz.2.2.2.1 a).trans l', fun Q q => sizeAtMost_mono3 l (h.sz.2.2.2.2 Q q)⟩,
    h.out.imp fun _ p => ⟨fun δ q i j => AlgebraicHeight.alg_bound_mono (p.1 δ q i j) l, p.2⟩, fun p e k _ _ _ a b => h.lang p e k a (l.trans_lt b)⟩
end

variable {T : AuxiliaryBounds} {m : T.termModel} {O : Subring AlgNumbers} {n : ℕ} {f g : T.R} {ι κ : Type}
variable (m O) in
def placeDividesInt (f g : T.R) : Prop := ∃ k, ∃ q ∈ adjoin O (range m.z), g ^ k = f * q
theorem coord_mem_adjoin2 (i : m.κ) : m.z i ∈ adjoin O (range m.z) := Algebra.subset_adjoin ⟨i, rfl⟩
theorem placeDividesInt.abelianProd {s : Finset ι} {f : ι → T.R} (h : ∀ i ∈ s, placeDividesInt m O (f i) g) : placeDividesInt m O (∏ i ∈ s, f i) g :=
  Finset.prod_induction f (placeDividesInt m O · g) (fun _ _ ⟨k, q, a, b⟩ ⟨k', q', a', b'⟩ =>
    ⟨k + k', _, mul_mem a a', by rw [pow_add, b, b', mul_mul_mul_comm]⟩) ⟨0, 1, one_mem _, by simp⟩ h
theorem placeDividesInt.trans {u : T.R} : placeDividesInt m O f g → placeDividesInt m O g u → placeDividesInt m O f u := fun ⟨k, _, a, b⟩ ⟨k', _, a', b'⟩ =>
  ⟨k' * k, _, mul_mem a (pow_mem a' k), by rw [pow_mul, b', mul_pow, b, mul_assoc]⟩
theorem divides_prod_of_mem {s : Finset ι} {f : ι → T.R} (h : ∀ i, f i ∈ adjoin O (range m.z)) {i : ι} (p : i ∈ s) :
    placeDividesInt m O (f i) (∏ i ∈ s, f i) := by
  classical
  exact ⟨1, _, prod_mem fun i _ => h i, by rw [pow_one, Finset.mul_prod_erase _ _ p]⟩

variable (O) in
theorem ratIndicator {D : Datum2} {C : D.ThetaFamilyData} {o : TorsionExponents T D} {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m) (li : normalizationMatrix.IsScaledLinearChange C o m ε) :
    (∀ c ∈ m.χ, ∃ A ∈ C.𝒯 3, ∀ l ∈ A, placeDividesInt m O (m.z (ε.symm l)) (m.generatorMonomial c)) ∧
      ∀ A ∈ C.𝒯 3, ∀ i, ∃ c ∈ m.χ, placeDividesInt m O (m.generatorMonomial c) (∏ l ∈ insert i A, m.z (ε.symm l)) := by
  classical
  obtain ⟨a, e, v1, v2, v3⟩ := is.hVertical
  obtain ⟨-, b, hb⟩ := li
  have rel : ∀ i, m.z i ^ (a + 2) = m.z (e.symm fun _ => ε i) * ∏ j, m.z (ε.symm (e i j)) := fun i => AuxiliaryBounds.eq_of_agree_on_eigenvectors fun x => by
    obtain ⟨s, p⟩ := v1 x
    obtain ⟨t, q⟩ := (o.im.2 _ _).1 (o.sc _ (pr_mem3 o x)).1
    have r : ∀ i, T.ev x (m.z i) = t * b * C.θ 3 (o.pr x) (ε i) := fun i => (congrArg (T.ev · _) q).trans (by
      rw [homogeneous_iff.1 (m.hOneLeZ2 i), hb _ (pr_mem3 o x), pow_one, mul_assoc])
    rw [show normProduct.translateWitt 1 (o.pr x) = o.pr x from (congrArg (Matrix.mulVec · _) L.realMatrix_one).trans (Matrix.one_mulVec _)] at p
    rw [pow_succ, map_mul, map_pow, map_mul, map_prod, p (e.symm _), congrArg₂ (· ^ (a + 1) * ·) (r i) (p i)]
    simp only [r, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  refine ⟨fun c h => ((v3 c).1 h).2.imp fun A h => ⟨h.1, fun l p => ?_⟩, fun A h i => ⟨.single (e.symm fun _ => i) (m.e - A.card) +
    ∑ l ∈ A, .single (e.symm fun _ => l) 1, (v3 _).2 ⟨by
      simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.sub_add_cancel (v2 A h)],
      A, h, fun l p => ⟨e.symm fun _ => l,
      Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.add_pos_right _ ?_)), 0, by simp⟩⟩, placeDividesInt.abelianProd fun k p => ?_⟩⟩
  · obtain ⟨i, q, j, rfl⟩ := h.2 l p
    exact ((divides_prod_of_mem (f := fun j => m.z (ε.symm (e i j))) (fun _ => coord_mem_adjoin2 _) (Finset.mem_univ j)).trans
      ⟨_, _, coord_mem_adjoin2 _, (rel i).trans (mul_comm _ _)⟩).trans (placeDividesInt.trans ⟨1, _, pow_mem (coord_mem_adjoin2 i) (c i - 1), by
        rw [pow_one, mul_pow_sub_one (Finsupp.mem_support_iff.1 q)]⟩ (divides_prod_of_mem (fun i => pow_mem (coord_mem_adjoin2 i) (c i)) q))
  · rw [Finsupp.finset_sum_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨l, p, by simp⟩
  · obtain ⟨l, q, rfl⟩ : ∃ l ∈ insert i A, k = e.symm fun _ => l := by
      by_contra! z
      rw [Finset.forall_mem_insert] at z
      exact Finsupp.mem_support_iff.1 p (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne z.1, Finsupp.finset_sum_apply,
          Finset.sum_eq_zero fun l q => Finsupp.single_eq_of_ne (z.2 l q), add_zero])
    exact placeDividesInt.trans ⟨_, 1, one_mem _, (mul_one _).symm⟩ (placeDividesInt.trans ⟨_, _, prod_mem fun _ _ => coord_mem_adjoin2 _,
      ε.apply_symm_apply l ▸ rel (ε.symm l)⟩ (divides_prod_of_mem (f := fun l => m.z (ε.symm l)) (fun _ => coord_mem_adjoin2 _) q))
theorem exists_mvPolynomial_aeval_eq (ε : m.κ ≃ κ) (h : f ∈ adjoin O (range m.z)) :
    ∃ Q : MvPolynomial κ AlgNumbers, (∀ e, Q.coeff e ∈ O) ∧ aeval (m.z ∘ ε.symm) Q = f := by
  obtain ⟨Q, e⟩ := (mem_adjoin_range_iff2 (O := O) (z := m.z ∘ ε.symm)).1 (by rwa [ε.symm.surjective.range_comp])
  exact ⟨MvPolynomial.map (algebraMap O AlgNumbers) Q, fun e => by rw [MvPolynomial.coeff_map]; exact Subtype.prop _,
    (MvPolynomial.aeval_map_algebraMap AlgNumbers _ Q).trans e⟩
theorem exists_homogeneous_cofactor (ε : m.κ ≃ κ) {j e : ℕ} (a : T.extendedDegree j f) (b : T.extendedDegree e g) (p : g ∈ adjoin O (range m.z)) (h : placeDividesInt m O f g) :
    ∃ (k d : ℕ) (Q : MvPolynomial κ AlgNumbers), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧ f * aeval (m.z ∘ ε.symm) Q = g ^ (k + 1) := by
  obtain ⟨k, q, cartanForm_map_one, complement_mul_add⟩ := h
  obtain ⟨Q, countable4, hQ⟩ := exists_mvPolynomial_aeval_eq ε (mul_mem cartanForm_map_one p)
  have r := fun i => AuxiliaryBounds.torusCoaction_homogeneous ((congrArg (T.extendedDegree i) (MvPolynomial.aeval_rename ε.symm m.z (MvPolynomial.homogeneousComponent i Q))).mp
    (homogeneous_aeval_coordinates m (MvPolynomial.homogeneousComponent_isHomogeneous i Q).rename_isHomogeneous))
  have := AuxiliaryBounds.torusCoaction_homogeneous (AuxiliaryBounds.extended_degree_pow b (k + 1))
  conv_lhs at this => rw [pow_succ, complement_mul_add, mul_assoc, ← hQ, map_mul, AuxiliaryBounds.torusCoaction_homogeneous a, ← Q.sum_homogeneousComponent]
  replace this := congrArg (·.coeff (e * (k + 1))) this
  simp only [map_sum, r, ← Polynomial.C_mul_X_pow_eq_monomial (a := f), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at this
  split_ifs at this
  exacts [⟨k, _, _, fun e => by rw [MvPolynomial.coeff_homogeneousComponent]; split_ifs; exacts [countable4 e, zero_mem O],
      MvPolynomial.homogeneousComponent_isHomogeneous _ Q, this⟩,
    ⟨k, 0, 0, fun _ => zero_mem O, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩,
    ⟨k, 0, 0, fun _ => zero_mem O, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩]
theorem exists_power_coeff_combination (ε : m.κ ≃ κ) [Fintype ι] {u b : ι → T.R} (hu : ∀ j, u j ∈ adjoin O (range m.z))
    (hb : ∀ j, b j ∈ adjoin O (range m.z)) {k : ℕ}
    (e : f ^ k = ∑ j, b j * u j) (p : g ∈ adjoin O (range m.z)) (h : placeDividesInt m O f g) (r : ι → ℕ) :
    ∃ (M : ℕ) (c : ι → MvPolynomial κ AlgNumbers), (∀ j e, (c j).coeff e ∈ O) ∧ g ^ M = ∑ j, aeval (m.z ∘ ε.symm) (c j) * u j ^ r j := by
  obtain ⟨l, q, cartanForm_map_one, complement_mul_add⟩ := h
  let I : Ideal (adjoin O (range m.z)) := .span (range fun j => ⟨u j, hu j⟩ ^ r j)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_of_pow_mem (I := I) (x := ⟨g, p⟩) (m := l * k) ((congrArg (· ∈ I.radical) (Subtype.ext (by
    simp [pow_mul, complement_mul_add, mul_pow, e]))).mp (I.radical.mul_mem_right (⟨q, cartanForm_map_one⟩ ^ k) (I.radical.sum_mem (t := .univ) fun j _ =>
      I.radical.mul_mem_left ⟨_, hb j⟩ (b := ⟨u j, hu j⟩) ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hM
  choose Q countable4 hQ using fun j => exists_mvPolynomial_aeval_eq ε (c j).2
  exact ⟨M, Q, countable4, by simpa [hQ] using congrArg Subtype.val hc.symm⟩

theorem mem_closure_and_place_divides (a : SubringExtensionData m n) (cs : ∀ q ∈ a.cs, q ∈ O) : a.u ∈ adjoin O (range m.z) ∧
    ∃ c ∈ m.χ, placeDividesInt m O (m.z (a.I 0)) a.u ∧ placeDividesInt m O (m.generatorMonomial c) a.u ∧ (a.u ≠ 0 → m.z (a.I 0) ≠ 0) := by
  obtain ⟨c, p, u, e, s⟩ := a.hu.2
  have z := fun i => Subring.subset_closure (s := algebraMap AlgNumbers T.R '' a.cs ∪ range m.z) (.inr ⟨i, rfl⟩)
  have l := (Subring.closure_le (t := (adjoin O (range m.z)).toSubring) (s := algebraMap AlgNumbers T.R '' a.cs ∪ range m.z)).2 (by
    rintro _ (⟨q, v, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ (⟨q, cs q v⟩ : O), coord_mem_adjoin2 i])
  have k : m.generatorMonomial c ∈ _ := prod_mem fun i _ => pow_mem (z i) _
  exact ⟨l (EtaleSubringBounds.mem_closure_and_place_divides a).1, c, p,
    ⟨1, _, l (mul_mem (mul_mem (s (.inr rfl)) k) (s (.inl rfl))), by rw [e]; ring⟩,
    ⟨1, _, l (mul_mem (mul_mem (z (a.I 0)) (s (.inr rfl))) (s (.inl rfl))), by rw [e]; ring⟩, fun h z => h (by simp [e, z])⟩

end PureShimura2.matrixSubring2.EtaleSubringBounds.N
