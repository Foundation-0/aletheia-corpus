/- Reading edition
Shows that bounded equations on nonzero scalar multiples suffice to test homogeneous
vanishing and uses this criterion to construct bounded period coordinate models.
-/

import P.SpecialPoints.A.AutomorphicReductionInputs
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.F.FramedFormsAndHolomorphicFunctions
import P.SpecialPoints.B.BoundedPolynomialEquationModels

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F
open PureShimura2 PureShimuraBounds2.termModel MvPolynomial Filter

theorem exists_imported_model_of_base_coordinates (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (nu : HasLocalProductExpansion.NumericalBounds) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) {D : Datum2} {M k n c R : ℕ}
    {θ : Vec2 D.n ℝ → Fin n → ℂ} {ζ' : ℂ} (M0 : 0 < M) (bs : scaleFactor5.ExpansionTermIndex M k θ) (c2 : 2 ≤ c) (hPowLe45 : n * n ≤ R) (hAdjoint : k * 2 ≤ R)
    (al : flagWeightsSatisfy R ζ') (exists_int_polynomial_same_zeros : ∀ r (G : MvPolynomial (Fin r) ℂ), productCoeff c G → ∃ H : MvPolynomial (Option (Fin r)) ℤ, SizeAtMost2 R H ∧
      ∀ x, aeval (fun o => o.elim ζ' x) H = 0 ↔ eval x G = 0)
    (g2 : ∀ u, (∀ G, productCoeff c G → (∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0) →
      ∀ k (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous k → (∀ y ∈ D.X, eval (θ y) P = 0) → eval u P = 0) :
    ∃ (r : ℕ) (θ' : Fin r → Frame2 D.L D.y₀ → ℂ), ImportedModel D.L D.y₀ θ' M R ζ' ∧ AuxiliaryBounds D θ θ' ζ' 2 := by
  classical
  have le : D.level2 M ≤ D.level2 1 := fun _ u => HasLocalProductExpansion.mem_level_one_of_isAut lv (HasLocalProductExpansion.isAut_unipotent_real lv u)
  obtain ⟨d, d0, hFrameRelation, up, hDescent⟩ := HasLocalProductExpansion.termModel.hAuxHeight lv fr ho le
  obtain ⟨⟨𝒯, b, one⟩, hBasis, hAtZero3, -, full⟩ := bs
  obtain ⟨m, hm⟩ : ∃ m : {t : Fin n // {t} ∈ 𝒯} → MvPolynomial (Fin n) ℂ, ∀ p, m p = X p.1 := ⟨_, fun _ => rfl⟩
  have hExistsNonzero : ∀ y ∈ D.X, ∃ p, eval (θ y) (m p) ≠ 0 := fun y u => by
    obtain ⟨T, a, z⟩ := b.model.ratIndicator y u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa [hm] using z⟩
  have mp : ∀ p, (m p).IsHomogeneous 1 ∧ (∀ K, m p ∈ Corresponds (Fin n) K) ∧
      (∃ Q, ∀ u, eval u (m p) = (∏ i ∈ {p.1}, u i) * eval u Q) ∧ ∀ u, eval u (m p) ≠ 0 → u ≠ 0 := fun p => by
    rw [hm]
    exact ⟨isHomogeneous_X _ _, fun _ => X_mem_coeff_subring _, ⟨1, by simp⟩, fun u h z => h (by simp [z])⟩
  obtain ⟨r, hRLe, ⟨e⟩⟩ : ∃ r ≤ R, Nonempty (Fin r ≃ {t : Fin n // {t} ∈ 𝒯} × Fin n) := ⟨_, (Fintype.card_prod _ _).le.trans
    ((Nat.mul_le_mul ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) (Fintype.card_fin n).le).trans hPowLe45),
    ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → MvPolynomial (Fin n) ℂ, ∀ s, μ s = m (e s).1 * X (e s).2 := ⟨_, fun _ => rfl⟩
  have hMuHomog : ∀ s, (μ s).IsHomogeneous 2 := fun s => by rw [hμ]; exact (mp _).1.mul (isHomogeneous_X _ _)
  have hMuMem : ∀ K s, μ s ∈ Corresponds (Fin n) K := fun K s => by rw [hμ]; exact mul_mem ((mp _).2.1 K) (X_mem_coeff_subring _)
  obtain ⟨g, hg⟩ : ∃ g : {t : Fin n // {t} ∈ 𝒯} → Fin n → Fin r, ∀ p i, e (g p i) = (p, i) := ⟨fun p i => e.symm (p, i), fun _ _ => e.apply_symm_apply _⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Vec2 D.n ℝ → Fin r → ℂ, ∀ y s, Θ y s = eval (θ y) (μ s) := ⟨_, fun _ _ => rfl⟩
  have res : ∀ y (t : ℂ) p, (t • Θ y) ∘ g p = (t * eval (θ y) (m p)) • θ y := fun y t p => funext fun i => by
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, hΘ, hμ, hg, map_mul, eval_X, mul_assoc]
  have hHomogEval : ∀ y (t : ℂ) p {j} {P : MvPolynomial (Fin n) ℂ}, P.IsHomogeneous j →
      eval (t • Θ y) (rename (g p) P) = (t * eval (θ y) (m p)) ^ j * eval (θ y) P := fun y t p j P h => by
    rw [eval_rename, res, MixedShimura2.toFiltration_smul2 h]
  have hEvalBind : ∀ y P, eval (θ y) (bind₁ μ P) = eval (Θ y) P := fun y P =>
    (MixedShimura2.eval_bind _ _ _).trans (congrArg (eval · P) (funext fun s => (hΘ y s).symm))
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p, eval (t • Θ y) (rename (g p) (m p)) ≠ 0 := fun y u t t0 => (hExistsNonzero y u).imp fun p n =>
    (hHomogEval y t p (mp p).1).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero t0 n)) n)
  have : ∀ s, ∃ f, IsForm2 D.L D.y₀ (D.level2 M) (k * 2) f ∧
      ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → f F = Θ y s / d F ^ (k * 2) := fun s => by
    have hThetaHomog : D.IsAutomorphicForm M (k * 2) (Θ · s) := by
      simp only [hΘ]
      exact ⟨HasLocalProductExpansion.eval_poly_mem_holomorphic_growth b.holomorphic _, fun γ u y v => (congrArg (eval · (μ s)) (funext fun i => (hAtZero3 i).2 γ u y v)).trans
        ((MixedShimura2.toFiltration_smul2 (hMuHomog s) _ (θ y)).trans (congrArg (· * _) (pow_mul _ _ _).symm))⟩
    obtain ⟨Q, hQ⟩ := (mp (e s).1).2.2.1
    exact hDescent _ _ hThetaHomog.1.1 hThetaHomog.2 (HasLocalProductExpansion.termModel.cusp_of_orders_11223 lv ch nu M0 b (e s).1.2 (HasLocalProductExpansion.eval_poly_mem_holomorphic_growth b.holomorphic (Q * X (e s).2)).2 hThetaHomog.2 fun y => by
      simp only [hΘ, hμ, map_mul, hQ, mul_assoc])
  choose θ' f1 f2 using this
  have hPowNeZero := fun y F h => pow_ne_zero (k * 2) (d0 y F h)
  have hThetaScale : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → (θ' · F) = (d F ^ (k * 2))⁻¹ • Θ y := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ cone2 D.L D.y₀ θ' W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Θ y := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (hPowNeZero y F h)), by rw [mul_smul, ← hThetaScale y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (hFrameRelation y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (hPowNeZero y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (hPowNeZero y F h)]; rfl⟩⟩
  have c1 : ∀ J ∈ D.X, ∀ P, (∀ x ∈ cone2 D.L D.y₀ θ' {J}, eval x P = 0) ↔ ∀ t : ℂ, t ≠ 0 → eval (t • Θ J) P = 0 := fun J u P =>
    ⟨fun h t t0 => h _ ((cn _ _).2 ⟨J, rfl, u, t, t0, rfl⟩), fun h x hx => by
      obtain ⟨_, rfl, -, t, t0, rfl⟩ := (cn _ _).1 hx
      exact h t t0⟩
  have gi : ∀ p, Function.Injective (g p) := fun p i j h => (Prod.ext_iff.1 ((hg p i).symm.trans ((congrArg e h).trans (hg p j)))).2
  choose H2 r2 h2 using fun p => exists_int_polynomial_same_zeros _ (rename (g p) (m p)) (by rw [hm, rename_X]; exact poly_bound_X (one_le_two.trans c2) _)
  refine ⟨r, θ', ⟨hRLe, ⟨_, mul_pos hBasis two_pos, hAdjoint, f1, fun j f hf x hx => ?_⟩, fun h => ?_, fun J a J' a' h => ?_, hSizeBound10 al,
    {H | SizeAtMost2 R H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ' (t • Θ y)) H = 0}, Set.range H2, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun K _ δ V => ⟨?_, ?_⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨p, n⟩ := nz y u t t0
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨P, h, hP⟩ := full (1 * j + j) φ ⟨(hOrderAux D _ le).1 ⟨_, a⟩, by
      rw [show k * (1 * j + j) = k * 2 * j by ring]; exact a.2.1⟩
    refine ⟨1 * j, rename (g p) P, rename (g p) (m p) ^ j, h.rename_isHomogeneous, (mp p).1.rename_isHomogeneous.pow j,
      by rw [map_pow]; exact pow_ne_zero _ n, fun J F hF => ?_⟩
    rw [hThetaScale J F hF, map_pow, hHomogEval _ _ _ h, hHomogEval _ _ _ (mp p).1, ← hP J hF.1, ← c J F hF, pow_mul (d F) (k * 2) j]
    have w := hPowNeZero J F hF
    generalize d F ^ (k * 2) = v at w ⊢
    generalize eval (θ J) (m p) = a
    obtain ⟨b, rfl⟩ : ∃ b, a = v * b := ⟨_, (mul_inv_cancel_left₀ w a).symm⟩
    rw [inv_mul_cancel_left₀ w]
    ring
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, n⟩ := nz y u t t0
    rw [eval_rename, ← e0] at n
    exact (mp p).2.2.2 _ n rfl
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    obtain ⟨p, n⟩ := hExistsNonzero J' a'
    have q := (res J' 1 p).symm.trans ((congrArg (· ∘ g p) e1).trans (res J t p))
    rw [one_mul] at q
    exact (b.sep J a J' a').1 ⟨_, mul_ne_zero (inv_ne_zero n) (left_ne_zero_of_smul
      (q.symm.trans_ne (smul_ne_zero n (b.model.ne J' a')))), by rw [mul_smul, ← q, inv_smul_smul₀ n]⟩
  · rintro _ (h | ⟨i, rfl⟩)
    exacts [h.1, r2 i]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, rfl⟩, (h2 p _).not.2 n⟩⟩
  · rintro ⟨h, _, ⟨p, rfl⟩, n⟩
    replace n : eval (x ∘ g p) (m p) ≠ 0 := (eval_rename _ _ _).symm.trans_ne ((h2 p _).not.1 n)
    replace h : ∀ G, productCoeff c G → (∀ y ∈ D.X, ∀ t : ℂ, eval (t • Θ y) G = 0) → eval x G = 0 := fun G a v =>
      let ⟨H, s, e⟩ := exists_int_polynomial_same_zeros _ G a
      (e x).1 (h H ⟨s, fun y u t _ => (e _).2 (v y u t)⟩)
    obtain ⟨Q, hQ⟩ := (mp p).2.2.1
    obtain ⟨y, u, l, hImage, el⟩ := b.model.image (x ∘ g p) ((mp p).2.2.2 _ n) ⟨_, p.2, left_ne_zero_of_mul ((hQ _).symm.trans_ne n)⟩
      (g2 _ fun G a v => (eval_rename _ _ _).symm.trans (h _ (productCoeff_rename2 (one_le_two.trans c2) (gi p) a) fun y u t => by
        rw [eval_rename, res]; exact eval_zero_of_nonzero_scalings (v y u) _))
    refine ⟨y, u, u, _, div_ne_zero (pow_ne_zero 2 hImage) n, funext fun s => ?_⟩
    have : eval x (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0 := h _
      (by simp only [hμ, hm, map_mul, rename_X]; exact quadratic_minor_bound c2 _ _ _ _) fun y u t => by
        rw [map_sub, map_mul, eval_X, hHomogEval _ _ _ (mp p).1, hHomogEval _ _ _ (hMuHomog s), ← hΘ, Pi.smul_apply, smul_eq_mul]
        ring
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, this, el, MixedShimura2.toFiltration_smul2 (hMuHomog s), hΘ]
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, Q = bind₁ μ (homogeneousComponent n P)}, ?_, Set.ext fun J => and_congr_right fun u =>
      ⟨fun w => ?_, fun w P a => (c1 J u P).2 ((joinedRays P _).2 fun n l => (hEvalBind J _).symm.trans (w _ ⟨P, a, n, l, rfl⟩))⟩⟩ <;>
      rintro _ ⟨P, a, n, l, rfl⟩
    · exact ⟨⟨_, Nat.mul_le_mul_left _ (l.trans (Nat.cast_le.1 (h P a).1)), (homogeneousComponent_isHomogeneous n P).aeval _ hMuHomog⟩,
        mem_coeff_subring_iff.1 (bind_mem_coeff_subring (homogeneous_component_mem_subring n (mem_coeff_subring_iff.2 (h P a).2)) (hMuMem K))⟩
    · exact (hEvalBind J _).trans ((joinedRays P _).1 ((c1 J u P).1 (w P a)) n l)
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ p, Q = rename (g p) P}, ?_, Set.ext fun J => and_congr_right fun u => ⟨fun w => ?_, fun w P a => ?_⟩⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, l, v⟩, o⟩ := h P a
      exact ⟨Nat.cast_le.2 (v.rename_isHomogeneous.totalDegree_le.trans (l.trans (Nat.le_mul_of_pos_left δ two_pos))),
        mem_coeff_subring_iff.1 (rename_mem _ (mem_coeff_subring_iff.2 o))⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      exact (c1 J u _).2 fun t _ => (hHomogEval _ _ _ v).trans (mul_eq_zero_of_right _ (w P a))
    · obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      obtain ⟨p, q⟩ := hExistsNonzero J u
      exact (mul_eq_zero.1 ((hHomogEval J 1 p v).symm.trans ((c1 J u _).1 (w _ ⟨P, a, p, rfl⟩) 1 one_ne_zero))).resolve_left
        (pow_ne_zero _ (mul_ne_zero one_ne_zero q))

attribute [local irreducible] A
theorem identity_symplectic_growth (D : Datum2) : SymplecticGrowth D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.partner 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [realMatrix, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem bounded_theta_pair_relation {G : ℕ → ℕ} {S : Scheme2} (nm : ExplicitInequalities2 G S) {D : Datum2} {M R : ℕ} (sd : isBoundedDatum D R) (l : logT M R) :
    coeffBound2 (G R) (scaledThetaPairs D.X ((S.C D).θ M) ((S.C D).θ M)) := by
  have hOneLeR : 1 ≤ R := l.1.trans_le l.2.2
  have z : flagWeightsSatisfy R (0 : ℝ) := coefficient_bound_of_small_int (n := 0) hOneLeR zero_le_one Int.cast_zero.symm
  have d := nm.inducedMap D D 1 0 M M R sd sd l l (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [coefficient_bound_of_small_int (n := 1) hOneLeR le_rfl Int.cast_one.symm, coefficient_bound_of_small_int (n := 0) hOneLeR zero_le_one Int.cast_zero.symm]) (fun _ => z) (identity_symplectic_growth D)
  simpa only [realMatrix, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem predicate_bound_mono2 {K α : Type} [Field K] [FiniteCoords K α] {T : thetaChar K} {S : T.W → α → Prop} {b c : ℕ} (h : isTypeInvariant T b S) (l : b ≤ c) : isTypeInvariant T c S :=
  fun w a w' a' e => h w a w' a' fun P Q p q => e P Q (polynomial_bound_mono2 p l) (polynomial_bound_mono2 q l)
theorem bounded_map_dup_snd {K α β : Type} [Field K] [FiniteCoords K α] [FiniteCoords K β] {b : ℕ} (l : 1 ≤ b) : ArithmeticCompatibleForms K b fun a : α × β => (a.2, a.2) := by
  rintro (j | j) <;> refine ⟨X (.inr j), poly_bound_X l _, fun a => ?_⟩ <;> rw [ev, eval_X] <;> rfl
theorem homogeneous_vanishing_of_bounded_tests (closureProps : K.polynomialClosureProperties ℂ) (defectIdeal : K.LatticeIndexBound) {α : Type} {Y : Set α} {n b b₀ : ℕ} {θ : α → Fin n → ℂ} (B : ScaleAtLeast65536 b) (f : b₀ ≤ b)
    (r1 : n ≤ b) (d : coeffBound2 b₀ (scaledThetaPairs Y θ θ)) (u : Fin n → ℂ)
    (hu : ∀ G, productCoeff (A 11 b) G → (∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0)
    (j : ℕ) (P : MvPolynomial (Fin n) ℂ) (p : P.IsHomogeneous j) (v : ∀ y ∈ Y, eval (θ y) P = 0) : eval u P = 0 := by
  have c0 : lexKey ℂ Unit = 0 := by
    unfold lexKey
    exact (Fintype.card_congr (β := Empty) (Equiv.refl _)).trans (by simp)
  have c1 : lexKey ℂ (Unit × (Fin n → ℂ)) = n := by
    unfold lexKey
    exact (Fintype.card_congr (β := (Empty ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have c2 : lexKey ℂ ((Fin n → ℂ) × (Fin n → ℂ)) = n + n := by
    unfold lexKey
    exact (Fintype.card_congr (β := (Fin n × Unit ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have d0 : coeffBound2 (A 1 b) (scaledThetaPairs Y θ θ) := predicate_bound_mono2 d (Setup6.standardProductBasis f)
  have q : ArithmeticCompatibleForms ℂ (A 1 b) fun a : Unit × (Fin n → ℂ) => (a.2, a.2) := bounded_map_dup_snd (Setup6.constantLift B (by decide))
  have d' : coeffBound2 (A 1 (A 1 b)) fun a : Unit × (Fin n → ℂ) => scaledThetaPairs Y θ θ (a.2, a.2) :=
    (closureProps _ _ (A 1 b) (Setup6.hundred_le_lam B) (c1.le.trans (Setup6.standardProductBasis r1)) (c2.le.trans (Setup6.ad (j := 0) B (Setup6.standardProductBasis r1) (Setup6.standardProductBasis r1)))).2.2.2.2.2.2
      complexEquality _ _ q d0
  have I : vanishingIdeal ℂ {x | scaledThetaPairs Y θ θ (x, x)} =
      Ideal.span {G ∈ vanishingIdeal ℂ {x | scaledThetaPairs Y θ θ (x, x)} | productCoeff (A 9 (A 1 (A 1 b))) G} :=
    ((defectIdeal Unit (Fin n) _ _ () (Setup6.hundred_le_lam (Setup6.hundred_le_lam B)) (c0.le.trans (Nat.zero_le _))
      ((Fintype.card_fin n).le.trans (Setup6.standardProductBasis (Setup6.standardProductBasis r1))) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  rw [Setup6.A_comp_eq_add, Setup6.A_comp_eq_add] at I
  have mem : ∀ P, P ∈ vanishingIdeal ℂ {x | scaledThetaPairs Y θ θ (x, x)} ↔ ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) P = 0 := fun P =>
    ⟨fun h y u s s0 => h _ ⟨y, u, s, s, s0, s0, rfl⟩, fun h x ⟨y, u, s, _, s0, _, e⟩ =>
      (congrArg (eval · P) (congrArg Prod.fst e)).trans (h y u s s0)⟩
  exact (Ideal.span_le (I := RingHom.ker (eval u))).2 (fun G q => hu G q.2 ((mem G).1 q.1))
    (I.le ((mem P).2 fun y w s _ => (MixedShimura2.toFiltration_smul2 p s _).trans (mul_eq_zero_of_right _ (v y w))))
theorem period_model_of_bounded_equations (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (nu : HasLocalProductExpansion.NumericalBounds) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (algebraic_height_properties : K.algebraicHeightProperties) (fl : K.boundedPrimitiveElementStatement)
    (closureProps : K.polynomialClosureProperties ℂ) (defectIdeal : K.LatticeIndexBound) (F : ℕ → ℕ) (g : StrongGrowth F) : PureShimuraBounds2.PeriodCoordinatesSatisfyDomain (hxPolar F) := fun D C M R sd hRSpec l => by
  obtain ⟨S, nm, rfl, -⟩ := hRSpec.rankStructure hRSpec
  obtain ⟨r1, ⟨k, hK, bs⟩, -, hSecondBound, -⟩ := nm.nm D M R sd l
  have d := bounded_theta_pair_relation nm sd l
  have f := g.hAtZero3 R
  have B : ScaleAtLeast65536 (F R) := le_trans (Setup6.hundred_le_lam (j := 9) sd.1) (g.le R)
  have N : A (15 + 1) (F R) ≤ hxPolar F R := Setup6.nat_le_iterate_of_bound g.toMonotoneWithAckermannLowerBound (by decide)
  generalize hFirstFamily R = b₀ at d f r1 hK hSecondBound
  generalize hxPolar F R = R' at N ⊢
  generalize F R = b at f B N
  replace r1 := r1.trans f
  obtain ⟨-, -, ζ', a1, -, a2, a3, -⟩ := fl (A 11 b) {z | flagWeightsSatisfy (A 11 b) z} (Setup6.hundred_le_lam B) fun _ h => h
  have e : A 1 (A 11 b) ≤ A 14 b := Setup6.A_comp_eq_add.le.trans (Setup6.ack_iterate_mono_index (by decide))
  obtain ⟨r, θ', h⟩ := exists_imported_model_of_base_coordinates lv fr ho ch nu hOrderAux l.1 bs (Setup6.constantLift (j := 11) B (by decide)) ((Setup6.segmentProfile B (Setup6.standardProductBasis r1) (Setup6.standardProductBasis r1)).trans N)
    ((Setup6.segmentProfile B (Setup6.standardProductBasis (hK.trans f)) (Setup6.constantLift B (by decide))).trans N) (weight_mono3 a1 ((Setup6.up e).trans N))
    (fun _ _ => exists_int_polynomial_same_zeros algebraic_height_properties a3 ((Setup6.ad B (Setup6.up e) (Setup6.ack_iterate_mono_index (by decide))).trans N) ((Setup6.segmentProfile B (Setup6.toPoint2 B e) (Setup6.up e)).trans N))
    (homogeneous_vanishing_of_bounded_tests closureProps defectIdeal B f r1 d)
  exact ⟨_, (Setup6.constantLift B (by decide)).trans N, r, θ', ζ', a2.ge (IntermediateField.subset_adjoin _ _ (weight_mono3 hSecondBound (Setup6.standardProductBasis f))), h⟩
end PureShimuraBounds2.F
