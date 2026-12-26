/- Reading edition
Proves basic facts about closed sets cut out by function families, lattice orbit images,
invariance of rank under GL action, level relations for conjugation, and finiteness of
translated orbits.
-/

import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.Siegel.T.ThetaPeriodicityAndCongruenceTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.UniformStatement
open Matrix Module MvPolynomial PureShimura2.Datum2
open Siegel2.F (coordForm relImage)
open PureShimura2.L (canonical_heights_holds3)
open PureShimura2.PrimeFiltrationFamily (subset_arithmetic_saturation mem_own_lie_domain lie_domain_eq_of_admissible)

section
variable {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} {f : A → ℂ}
theorem zero_set_closed (h : f ∈ 𝓕) : Siegel2.F.Closed2 X 𝓕 {x ∈ X | f x = 0} := ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem closed_subset (h : Siegel2.F.Closed2 X 𝓕 W) : W ⊆ X := let ⟨_, _, e⟩ := h; fun _ a => (e.subset a).1
theorem closed_iterate_eq : Siegel2.F.Closed2 X {f | Siegel2.F.Closed2 X 𝓕 {x ∈ X | f x = 0}} = Siegel2.F.Closed2 X 𝓕 := by
  refine funext fun W => propext ⟨?_, fun ⟨T, a, e⟩ => ⟨T, fun f b => zero_set_closed (a b), e⟩⟩
  rintro ⟨T, a, rfl⟩
  refine ⟨{g ∈ 𝓕 | ∀ x ∈ X, (∀ f ∈ T, f x = 0) → g x = 0}, fun _ => And.left, Set.ext fun x => and_congr_right fun m =>
    ⟨fun h g b => b.2 x m h, fun h f b => ?_⟩⟩
  obtain ⟨S, c, d⟩ := a b
  exact (d.symm.subset ⟨m, fun g k => h g ⟨c k, fun z p q => (d.subset ⟨p, q f b⟩).2 g k⟩⟩).2
end

section
variable {n : ℕ} {Γ : Subgroup (IntGL n)} {γ : IntGL n} {S S' : Set (Vec2 n ℝ)}
theorem action_inv_action3 (γ : IntGL n) (x : Vec2 n ℝ) : act2 γ⁻¹ (act2 γ x) = x := by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
theorem image_eq_of_inv_image (h : act2 γ⁻¹ '' S = S') : act2 γ '' S' = S := by rw [← h, ← L.arithmeticAction_mul_apply, mul_inv_cancel, L.arithmeticAction_one_apply]
theorem orbit_hull_mono (h : S ⊆ S') : orbitSet Γ S ⊆ orbitSet Γ S' := fun _ ⟨γ, a, x, b, e⟩ => ⟨γ, a, x, h b, e⟩
theorem orbit_image_eq (h : γ ∈ Γ) : orbitSet Γ (act2 γ '' S) = orbitSet Γ S := Set.ext fun _ =>
  ⟨fun ⟨δ, a, _, ⟨x, b, c⟩, e⟩ => ⟨δ * γ, Γ.mul_mem a h, x, b, by rw [PrimeFiltrationFamily.arithmeticAction_mul_apply, c, e]⟩,
    fun ⟨δ, a, x, b, e⟩ => ⟨δ * γ⁻¹, Γ.mul_mem a (Γ.inv_mem h), _, ⟨x, b, rfl⟩, by rw [PrimeFiltrationFamily.arithmeticAction_mul_apply, action_inv_action3, e]⟩⟩
theorem finrank_map_gl (γ : IntGL n) (U : RationalSubspace n) : finrank ℚ (U.map (castMap2 γ).mulVecLin) = finrank ℚ U :=
  (U.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (L.cast_integral_matrix_inv_products γ).1))).finrank_eq.symm
end

variable {D : Datum2} {T : GaloisCorrespondence2 D} {σ : ℂ ≃+* ℂ} {x x' y y' : Vec2 D.n ℝ} {u v : ℕ → SquareMatrix D.n ℤ} {M N : ℕ} {γ : IntGL D.n}
  {U V : RationalSubspace D.n} {B W : Set (Vec2 D.n ℝ)}
theorem isAut_unipotent_real (h : γ ∈ D.level2 M) : IsAut2 D.L D.y₀ γ := (((canonical_heights_holds3 D M).1 γ).1 h).1
theorem roundedWeight_le_scaled (d : M ∣ N) : D.level2 N ≤ D.level2 M := Subgroup.closure_mono fun _ h => ⟨h.1, sameValueAt_of_dvd d h.2⟩
theorem conj_level_three_of_matching (m : T.GaloisCompatibleData σ y y' u) (k : T.IsConjugateAtLevel σ v N x x') : T.IsConjugateAtLevel σ u 3 x x' :=
  let ⟨w, k, _⟩ := k; ⟨w, k, sameValueAt_trans (T.wf _ _ _ _ k).2.2.1 (sameValueAt_symm (T.wf _ _ _ _ m).2.2.1)⟩
theorem conj_level_of_dvd (m : T.GaloisCompatibleData σ y y' u) (p : 0 < M) (d : N ∣ M) (k : T.IsConjugateAtLevel σ u M x x') : T.IsConjugateAtLevel σ u N x x' :=
  let ⟨w, k, c⟩ := k
  ⟨w, k, sameValueAt_trans ((T.wf _ _ _ _ k).2.2.2.1 N M p d) (sameValueAt_trans (sameValueAt_of_dvd d c) (sameValueAt_symm ((T.wf _ _ _ _ m).2.2.2.1 N M p d)))⟩
theorem finite_translate_orbits (h : HasLocalProductExpansion.IntegralOverCoordinates D 1 (D.level2 M)) (S : Set (Vec2 D.n ℝ)) :
    {Z | ∃ γ ∈ D.level2 3, Z = orbitSet (D.level2 M) (act2 γ '' S)}.Finite := by
  have := h.2
  refine (Set.finite_range fun q : D.level2 1 ⧸ (D.level2 M).subgroupOf (D.level2 1) => orbitSet (D.level2 M) (act2 q.out.1⁻¹ '' S)).subset ?_
  rintro _ ⟨γ, a, rfl⟩
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul ((D.level2 M).subgroupOf (D.level2 1)) ⟨γ⁻¹, inv_mem (roundedWeight_le_scaled (one_dvd 3) a)⟩
  refine ⟨_, (congrArg (fun z : D.level2 1 => orbitSet (D.level2 M) (act2 z.1⁻¹ '' S)) e).trans ?_⟩
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, L.arithmeticAction_mul_apply, orbit_image_eq (inv_mem δ.2)]
theorem exists_mem_cover_of_irreducible (hB : B ⊆ D.X) (ne : x ∈ B) (exists_torsion_mul_eval_ne_zero : D.IsAnalyticallyIrreducible B) {𝒞 : Set (Set (Vec2 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions Y) (cast_val_of_dvd : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra! hc
  suffices ∃ f, D.IsHolomorphicAtIdentity f ∧ (∀ Y ∈ 𝒞, ∀ x ∈ Y, f x = 0) ∧ ¬ ∀ x ∈ B, f x = 0 from
    let ⟨_, _, a, b⟩ := this; b fun x m => let ⟨Y, c, d⟩ := cast_val_of_dvd m; a Y c x d
  clear cast_val_of_dvd
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩, by simp, fun h => one_ne_zero (h _ ne)⟩
  | @insert Y s _ _ ih =>
    rw [Set.forall_mem_insert] at cl hc
    obtain ⟨f, ⟨φ, a, b⟩, hFSpec, f1⟩ := ih cl.2 hc.2
    obtain ⟨S, c, e⟩ := cl.1
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ¬ ∀ x ∈ B, g x = 0 := by
      by_contra! k
      exact hc.1 fun x m => e.symm.subset ⟨hB m, fun g l => k g l x m⟩
    obtain ⟨ψ, a', b'⟩ := (c g1).1
    exact ⟨f * g, ⟨φ * ψ, a.mul a', fun y m => congrArg₂ (· * ·) (b y m) (b' y m)⟩, Set.forall_mem_insert.2
      ⟨fun x m => mul_eq_zero_of_right _ ((e.subset m).2 g g1), fun Z l x m => mul_eq_zero_of_left (hFSpec Z l x m) _⟩,
      fun k => (exists_torsion_mul_eval_ne_zero f g ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ k).elim f1 g2⟩

section
variable (m0 : FrobeniusNorm) (m : T.GaloisCompatibleData σ y y' u)
include m0 m
theorem eq_of_comp_equiv_symm_eq : ∃ u', T.GaloisCompatibleData σ.symm y' y u' ∧ ∀ N, 0 < N → flip (T.IsConjugateAtLevel σ u N) = T.IsConjugateAtLevel σ.symm u' N :=
  let ⟨u', _, a, b⟩ := (m0 D T σ y y' u m).1
  ⟨u', a, fun N p => funext₂ fun x' x => propext (b N p x x')⟩
theorem jet_block_map_eq_top (p : 0 < M) (d : 3 ∣ M) (h : x' ∈ D.X) : ∃ x, T.IsConjugateAtLevel σ u M x x' :=
  let ⟨_, a, b⟩ := eq_of_comp_equiv_symm_eq m0 m
  (T.tot M _ _ _ _ p d a x' h).imp fun x => (congrFun₂ (b M p) x' x).mpr
theorem mem_iff_mem_image_of_conj (p : 0 < M) (d : 3 ∣ M) (w : orbitSet (D.level2 M) W = W) (r : T.IsConjugateAtLevel σ u M x x') : x ∈ W ↔ x' ∈ relImage (T.IsConjugateAtLevel σ u M) W :=
  ⟨fun a => ⟨x, a, r⟩, fun ⟨z, a, b⟩ => w.subset (orbit_hull_mono (Set.singleton_subset_iff.2 a)
    ((((m0 D T σ y y' u m).2.2.2 M z x' p d b).2 x x' r).2 (subset_arithmetic_saturation _ _ rfl)))⟩
end

open Classical in
theorem trace_height_bound (tr : Siegel2.F.HasPairedFlagTransfer) (hPrimeCase : CharacterizationStatement) (m0 : FrobeniusNorm) : CorrespondencePreservesClosedSets := by
  intro D M κ _ θ 𝒯 p d b T σ y y' u co m W w
  have z := hPrimeCase D M κ θ 𝒯 p d b
  have f : ∀ {σ y y' u}, T.GaloisCompatibleData σ y y' u → ∀ f : _ → ℂ, Siegel2.F.Closed2 D.X (coordForm θ) {x ∈ D.X | f x = 0} → ∃ f' : _ → ℂ,
      Siegel2.F.Closed2 D.X (coordForm θ) {x ∈ D.X | f' x = 0} ∧ ∀ x x', T.IsConjugateAtLevel σ u M x x' → (f x = 0 ↔ f' x' = 0) := fun {σ _ _ u} m f a => by
    have c := (z _).2 (co M _ _ _ _ p d m _ ((z _).1 a))
    have e := fun x x' => mem_iff_mem_image_of_conj m0 m p d ((z _).1 a).2 (x := x) (x' := x')
    generalize relImage (T.IsConjugateAtLevel σ u M) _ = Z at c e
    refine ⟨fun x => if x ∈ Z then 0 else 1, ?_, fun x x' r => ((and_iff_right (T.wf _ _ _ _ r.choose_spec.1).1).symm.trans
      (e x x' r)).trans (by simp)⟩
    convert c using 1
    exact Set.ext fun x => by simpa using @closed_subset _ _ _ _ c x
  obtain ⟨u', m', e⟩ := eq_of_comp_equiv_symm_eq m0 m
  have := (tr _ D.X {f | Siegel2.F.Closed2 D.X (coordForm θ) {x ∈ D.X | f x = 0}} _ ⟨fun _ _ ⟨_, a, _⟩ => (T.wf _ _ _ _ a).imp_right And.left,
    T.tot M _ _ _ _ p d m, fun _ => jet_block_map_eq_top m0 m p d, f m, fun g a => (f m' g a).imp fun _ => And.imp_right fun h x x' r =>
      (h x' x ((congrFun₂ (e M p) x' x).mp r)).symm⟩).2 W
  simp only [Siegel2.F.chains2, Siegel2.F.Subvariety2, closed_iterate_eq] at this ⊢
  exact ⟨(this w).1, (this w).2.1, (this w).2.2.2⟩

theorem exists_transformed_polynomial {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (A : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 * k) ∧
      ∀ a b : κ → ℂ, Siegel2.NonzeroScalarProportional (fun i => σ (a i)) (A *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  refine ⟨_, h.eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun i => ∑ j, C (A i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X ℂ j).C_mul _, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e₁ : (eval b).comp (C.comp (σ : ℂ →+* ℂ)) = σ := RingHom.ext fun _ => eval_C _
  have e₂ : (fun i => eval b (∑ j, C (A i j) * MvPolynomial.X j)) = fun i => s * (σ ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e₁, e₂, Siegel2.CongruenceAndGaloisLifting.evalTwo_smul_of_isHomogeneous h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← σ.map_eq_zero_iff]
  exact Eq.congr_left (eval₂_comp (σ : ℂ →+* ℂ) a P)

theorem pre_finiteness_statement_holds (hPrimeCase : CharacterizationStatement) (m0 : FrobeniusNorm) : PointMorphisms := by
  intro D C M σ y y' u p d m W w
  have z := hPrimeCase D M _ _ _ p d (C.base M p d).1
  obtain ⟨S, a, rfl⟩ := (z W).2 w
  obtain ⟨A, -, h⟩ := C.lin M σ y y' u p d m
  refine (z _).1 ⟨{g ∈ coordForm (C.θ M) | ∃ f ∈ S, ∀ x x', (correspondenceOfDatum C).IsConjugateAtLevel σ u M x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left,
    Set.ext fun x' => ⟨fun ⟨x, b, r⟩ => ⟨(C.wf _ _ _ _ r.choose_spec.1).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩,
      fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := jet_block_map_eq_top m0 m p d b.1
  refine ⟨x, ⟨(C.wf _ _ _ _ r.choose_spec.1).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := exists_transformed_polynomial σ A h1
  have e := fun x x' (r : (correspondenceOfDatum C).IsConjugateAtLevel σ u M x x') => let ⟨v, k, c⟩ := r; e _ _ ((h x (C.wf _ _ _ _ k).1).2 x' v k c)
  exact (e x x' r).2 (b.2 _ ⟨⟨_, Q, q, fun _ => trivial, rfl⟩, _, c, e⟩)

theorem slotLabels (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (alg : ThetaAlgebraicityFromTorsion) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (idx : HasLocalProductExpansion.ComponentBoundsTransfer) (m0 : FrobeniusNorm) : DiagonalAbsoluteValueEstimates := by
  intro D T σ x' x u U y B co m hn hx' hB exists_torsion_mul_eval_ne_zero h
  obtain ⟨u', m', fl⟩ := eq_of_comp_equiv_symm_eq m0 m
  suffices ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ D.level2 3, Y = act2 γ '' D.subspaceSlice U y ∧ x ∈ Y}, ∀ b ∈ B, ∃ z ∈ Y, T.IsConjugateAtLevel σ u n b z by
    obtain ⟨_, ⟨γ, a, rfl, b⟩, c⟩ := Siegel2.CongruenceAndGaloisLifting.exists_uniform_witness_of_dvd_mono (((fieldInput2 D U y hn).1 {x} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m).2.1)
      isCompact_singleton).subset (by exact fun Y ⟨γ, a, e, b⟩ => ⟨⟨γ, isAut_unipotent_real a, e⟩, x, b, rfl⟩))
      (fun Y n => ∀ b ∈ B, ∃ z ∈ Y, T.IsConjugateAtLevel σ u n b z) (fun Y n n' p d c b k => (c b k).imp fun _ => And.imp_right (conj_level_of_dvd m p d)) this
    exact ⟨γ, a, b, c⟩
  intro n hNPos
  have p := Nat.mul_pos three_pos hNPos
  have d := dvd_mul_right 3 n
  obtain ⟨_, θ, 𝒯, b⟩ := base D _ p d
  have cl : ∀ γ ∈ D.level2 3, approxClosure D (3 * n) (orbitSet (D.level2 (3 * n)) (act2 γ '' D.subspaceSlice U y)) := fun γ a =>
    let ⟨c, e, _⟩ := PrimeFiltrationFamily.translateWitt canonical_heights_holds3 map_arithmeticAction2 (isAut_unipotent_real a) hn
    e ▸ (hPrimeCase D _ _ θ 𝒯 p d b _).1 (alg D _ _ θ 𝒯 p d b _ _ c).1.1
  obtain ⟨_, ⟨_, ⟨γ, a, rfl⟩, rfl⟩, s⟩ := exists_mem_cover_of_irreducible hB hx' exists_torsion_mul_eval_ne_zero ((finite_translate_orbits ((idx D).1 _ p) (D.subspaceSlice U y)).image
    (relImage (T.IsConjugateAtLevel σ.symm u' (3 * n)))) (by rintro _ ⟨_, ⟨γ, a, rfl⟩, rfl⟩; exact (co _ _ _ _ _ p d m' _ (cl γ a)).1) fun b k => by
      obtain ⟨_, ⟨γ, a, z, c, rfl⟩, r⟩ := h b k
      obtain ⟨_, r'⟩ := T.tot _ _ _ _ _ p d m b (hB k)
      obtain ⟨δ, a', _, rfl, rfl⟩ := (((m0 D T σ x' x u m).2.2.2 3 _ _ three_pos dvd_rfl r).2 _ _ (conj_level_three_of_matching m r')).1 (subset_arithmetic_saturation _ _ rfl)
      exact ⟨_, ⟨_, ⟨δ * γ, mul_mem a' a, rfl⟩, rfl⟩, _, subset_arithmetic_saturation _ _ ⟨z, c, PrimeFiltrationFamily.arithmeticAction_mul_apply δ γ z⟩, (congrFun₂ (fl _ p) _ b).mp r'⟩
  obtain ⟨δ, a', z, c, e⟩ := (mem_iff_mem_image_of_conj m0 m' p d (cl γ a).2 ⟨u', m', congr_refl2⟩).2 (s hx')
  rw [← orbit_image_eq a', ← L.arithmeticAction_mul_apply, ← fl _ p] at s
  refine ⟨_, ⟨δ * γ, mul_mem (roundedWeight_le_scaled d a') a, rfl, L.arithmeticAction_mul_apply δ γ _ ▸ ⟨z, c, e.symm⟩⟩, fun b k => ?_⟩
  obtain ⟨_, ⟨ε, a₂, z, c, rfl⟩, v, k, r⟩ := s k
  exact ⟨z, c, conj_level_of_dvd m p (dvd_mul_left n 3) ⟨_, action_inv_action3 ε z ▸ ((m0 D T σ _ _ v k).2.2.1 ε⁻¹ (inv_mem (roundedWeight_le_scaled d a₂))).1,
    (one_mul (u (3 * n))).subst (sameValueAt_mul2 (((canonical_heights_holds3 D _).1 _).1 (inv_mem a₂)).2 r)⟩⟩

theorem hPowerLower2 (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (hInput30 : PrimeFiltrationFamily) (alg : ThetaAlgebraicityFromTorsion) (minLie : F.MinimalLieDomainProperties) (hFieldInput7 : F.GeneralPositionDensity) (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) (m0 : FrobeniusNorm) (tr : CorrespondencePreservesClosedSets)
    (slotLabels : DiagonalAbsoluteValueEstimates) (widthFactor : ValuativeCertificate) : growthStatement := by
  intro D T σ y' y u₀ U y₀ co m ht
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  obtain ⟨u', m', fl⟩ := eq_of_comp_equiv_symm_eq m0 m
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  replace tr := tr D 3 _ θ 𝒯 three_pos dvd_rfl b T
  have hAlgSpec := (tr _ _ _ _ co m' _ (alg U y₀ ht.1).1.1).2.2.1 (alg U y₀ ht.1).1
  rw [← fl 3 three_pos] at hAlgSpec
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, baseIndicator⟩, cast_val_of_dvd, exists_torsion_mul_eval_ne_zero, invLambdaPow, mono⟩ := hInput30 D 3 _ θ 𝒯 three_pos dvd_rfl b _ hAlgSpec
  obtain ⟨c, e, -⟩ := tr _ _ _ _ co m _ (zero_set_closed hh)
  obtain ⟨⟨S, s1, s2⟩, hSSpec⟩ := (hPrimeCase D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 c
  obtain ⟨f, f1, z, hZMem, hFzNe⟩ : ∃ f ∈ S, ∃ z ∈ D.subspaceSlice U y₀, f z ≠ 0 := by
    by_contra! k
    obtain ⟨t, a, r⟩ := hw
    exact baseIndicator ((e w t r).2 (hSSpec.subset (orbit_hull_mono (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) a))).2
  obtain ⟨O, hOOpen, hPreimage⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := hFieldInput7 D U y₀ O ht.1 hOOpen ⟨z, (hPreimage.subset ⟨hFzNe, hZMem.1⟩).1, hZMem⟩
  obtain ⟨x'', r⟩ := jet_block_map_eq_top m0 m three_pos dvd_rfl hg.1.1
  have k : x'' ∈ relImage (flip (T.IsConjugateAtLevel σ u₀ 3)) (orbitSet (D.level2 3) (D.subspaceSlice U y₀)) := ⟨x, subset_arithmetic_saturation _ _ hg.1, r⟩
  obtain ⟨ε, a, x', hx', rfl⟩ := cast_val_of_dvd x'' k fun h0 => (hPreimage.symm.subset ⟨x1, hg.1.1⟩).1
    ((s2.subset ⟨x'', ⟨closed_subset hAlgSpec.1 k, h0⟩, r⟩).2 f f1)
  obtain ⟨v, m₁, -⟩ := r
  have m₂ := ((m0 D T σ _ x v m₁).2.2.1 ε⁻¹ (inv_mem a)).2
  rw [action_inv_action3] at m₂
  obtain ⟨δ, a', ⟨t, t1, t2⟩, hDeltaSpec⟩ := slotLabels D T σ x' x _ U y₀ B co m₂ ht.1 hx' (hB.trans (closed_subset hAlgSpec.1)) exists_torsion_mul_eval_ne_zero fun b k =>
    (hB k).imp fun _ => And.imp_right (conj_level_three_of_matching m₂)
  rw [image_eq_of_inv_image (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, action_inv_action3])), ← lie_domain_eq_of_admissible hg.1.2] at hDeltaSpec
  exact ⟨U', x', x, _, (invLambdaPow x' hx').1, hg, m₂, widthFactor D T σ x' x _ U U' B m₂ (((minLie D U y₀).2 ht).1 x hg.1) (lie_domain_eq_of_admissible hg.1.2 ▸ hg :)
    hx' hDeltaSpec (invLambdaPow x' hx').1 mono, (hAlgSpec.2.2 _ _ (alg U' x' (invLambdaPow x' hx').1.1).1.1 (zero_set_closed hh) fun t a => (em (h t = 0)).elim
      (fun z => .inr ⟨closed_subset hAlgSpec.1 a, z⟩) fun z => .inl (orbit_hull_mono (invLambdaPow x' hx').2 (cast_val_of_dvd t a z))).resolve_right fun s => baseIndicator (s hw).2⟩

end PureShimura2.LinearGroup.UniformStatement
