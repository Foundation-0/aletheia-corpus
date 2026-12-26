/- Reading edition
Combines polynomial action data at two levels with a commensurator element to produce
action data at a common level, and finds nonzero invertible elements in level subrings.
-/

import P.PureShimura.E.EtaleLevelFixedSubrings
import P.PureShimura.D.DerivationStableSubringsAndInversion
import P.PureShimura.V.ValuationPointLiftsForFiniteTypeAlgebras

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ExtendStep
open NumberField PureShimura2.normProduct CompatibleTransport pointAtSix Subring PureShimura2.AsympMonotone.T IsLocalRing

theorem exists_int_fraction_repr {K : Type} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) {x : K} (m : x ∈ U) :
    ∃ a s : 𝓞 K, (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ U ∧ x = a / s := by
  set f : 𝓞 K →+* U := (algebraMap _ K).codRestrict U.toSubring fun a => mem_valuation_subring_of_integral3 (R := ℤ) a.2 U fun n => by simp
  have hInvMem : ∀ s, s ∉ (maximalIdeal U).comap f → (algebraMap _ K s)⁻¹ ∈ U := fun s hs => (U.valuation_le_one_iff _).mp (by
    rw [map_inv₀, show U.valuation (algebraMap _ K s) = 1 from (U.valuation_eq_one_iff (f s)).mp (of_not_not hs), inv_one])
  have ne : (maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    rw [div_eq_mul_inv]; exact mul_mem (f a).2 (hInvMem s fun m => nonZeroDivisors.ne_zero hs (e.le m))
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, inferInstance, ne⟩
  obtain ⟨a, s, hs, rfl⟩ := (ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K)
    (by rintro x ⟨a, s, hs, rfl⟩; exact mul_mem (f a).2 (hInvMem s hs)) h).ge m
  exact ⟨a, s, fun e => hs (by rw [show s = 0 from Subtype.ext e]; exact zero_mem _), hInvMem s hs, (div_eq_mul_inv _ _).symm⟩
theorem exists_point_valuation {O A : Type} (K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra K ℂ] (V : ValuationSubring ℂ) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A] {g : O →+* ℂ}
    (j : Function.Injective g) (u : ∀ a, g a ∈ V) (w : ∀ a ∈ maximalIdeal O, V.valuation (g a) < 1) (i : Function.Injective (algebraMap O A))
    {I : Ideal A} (n : I ≠ ⊤) : ∃ x : A →+* ℂ, (∀ a ∈ I, x a = 0) ∨
      (∀ o, x (algebraMap O A o) = g o) ∧ ∀ a, x a ∈ V ∧ (a ∈ I → V.valuation (x a) < 1) := by
  obtain ⟨m, hm, l⟩ := I.exists_le_maximal n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases c : algebraMap O A π ∈ m
  · let _ := g.toAlgebra
    have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr j
    obtain ⟨x, -, hx⟩ := AsympMonotone.T.lift V u w hπ m c ⊥ bot_le fun h => hπ.ne_zero (i (h.trans (map_zero _).symm))
    exact ⟨x, .inr ⟨x.commutes, fun a => ⟨(hx a).1, fun h => (hx a).2.2.2 (l h)⟩⟩⟩
  obtain ⟨x, h⟩ := exists_point_vanishing_maximal (O := O) K m fun o h => by_contra fun z => by
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z hπ
    rw [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map _)] at h
    exact c (hm.isPrime.mem_of_pow_mem _ h)
  exact ⟨x, .inl fun a u => h a (l u)⟩

variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y : Vec2 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N : ℕ} {α : SquareMatrix D.n ℚ} {i i' : Fin (C.r 3)} {H : Transfer4.WeightedLieData s.N l}
theorem exists_nonzero_invertible_level_element (o : W.PolynomialAction O M i S) : ∃ h, ∃ m : h ∈ W.normalization4 (W.Z ⊤ i), h ∈ W.logT M ∧ h ≠ 0 ∧ h⁻¹ ∈ W.normalization4 (S ⊔ constantLift W.F ⊤) ∧ S ≤ awaySubring _ h m := by
  obtain ⟨-, -, h, a, b, c, e⟩ := o
  obtain ⟨n, u⟩ := e 1 (one_mem _)
  exact ⟨h, intClosure_mono (chartSubring_mono le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ u)), a, b,
    intClosure_mono (sup_le_sup_left (constantLift_mono le_top) _) c, fun x m => let ⟨n, u⟩ := e x m; ⟨_, intClosure_mono (chartSubring_mono le_top) u⟩⟩
theorem constants_le_comap_action (h : constantLift W.F O ≤ T) : constantLift W.F O ≤ T.comap (W.π α : W.F →+* W.F) :=
  lift_le2 fun c m => h (((W.π α).commutes c).symm ▸ algebraMap_mem5 m :)
variable (A : W.FieldOfDefinition H N)
include A
theorem polynomial_action_of_commensurator (k : IsBoundedIsogeny D D d α) (o : W.PolynomialAction O M i S) (o' : W.PolynomialAction O' M' i' S') (n : W.ζ 1 i ≠ 0) (n' : W.ζ 1 i' ≠ 0) (f' : ∀ l, W.f i' l ∈ S')
    (hL : IsPositiveMultipleOfThree L) (e : M ∣ L) (e' : M' * d ^ 2 ∣ L) (r : S ≤ T) (r' : W.pS α S' ≤ T) (v : T ≤ W.logT L)
    (w : T ≤ W.normalization4 (S ⊔ W.pS α S' ⊔ constantLift W.F ⊤)) : W.PolynomialAction ⊤ L i T := by
  obtain ⟨h, m, hl, h0, hi, ha⟩ := exists_nonzero_invertible_level_element o
  obtain ⟨g, m', hgMem, hgNeZero, gi, ga⟩ := exists_nonzero_invertible_level_element o'
  have z := A.zeta_action_ne_zero k n'
  have hDivNeZero := div_ne_zero z n
  have stepFamily := (A.val d α k i i').1
  have omega_inl2 := invariantSubring_mono_of_dvd ((mul_dvd_mul_right o'.1.2 _).trans e') (A.zeta_ratio_mem_invariant k i i')
  have hPiMapsInto : ∀ a ∈ W.normalization4 (S' ⊔ constantLift W.F ⊤), W.π α a ∈ W.normalization4 (T ⊔ constantLift W.F ⊤) := fun a => map_mem_intClosure (W.π α : W.F →+* W.F) fun _ t => le_intClosure
    (sup_le (map_le_iff_le_comap.1 (r'.trans le_sup_left)) (constants_le_comap_action le_sup_right) t)
  have hPermExpansion := hPiMapsInto _ (intClosure_mono (chartSubring_le le_sup_right fun l => le_sup_left (a := S') (f' l)) (A.val d _ (rationalAut_inv k) i' i).1)
  rw [(A.spliceComm d α d _ k (rationalAut_inv k)).1, rationalAut_inv_mul k, ← inv_div] at hPermExpansion
  have hPiMapsZ : ∀ a ∈ W.normalization4 (W.Z ⊤ i'), W.π α a ∈ awaySubring _ _ stepFamily := fun a u => intClosure_le_awaySubring stepFamily le_rfl (map_mem_intClosure (W.π α : W.F →+* W.F) (fun _ t => le_intClosure
    (chartSubring_le (constants_le_comap_action ((le_sup_left.trans le_intClosure).trans (le_awaySubring stepFamily))) (fun l => ⟨1, by
      convert (A.val d α k i l).1 using 1
      rw [RingHom.coe_coe, A.action_ratio_eq k]; field_simp⟩) t)) u)
  generalize W.ζ α i' / W.ζ 1 i = ω at *
  obtain ⟨t, htSpec⟩ := hPiMapsZ g m'
  have hNonzero35 : W.π α g ≠ 0 := (map_ne_zero _).2 hgNeZero
  have hMulMem := mul_mem m (mul_mem stepFamily htSpec)
  have hInvMemSpan : ∀ x, x ≠ 0 → ∀ b ∈ W.normalization4 (W.Z ⊤ i), h * (ω * (ω ^ t * W.π α g)) = b * x → x⁻¹ ∈ awaySubring _ _ hMulMem := fun x x0 b u q =>
    ⟨1, by rwa [pow_one, q, mul_inv_cancel_right₀ x0]⟩
  refine ⟨hL, v, _, mul_mem (invariantSubring_mono_of_dvd e hl) (mul_mem omega_inl2 (mul_mem (pow_mem omega_inl2 t) (invariantSubring_mono_of_dvd e' (A.action_mem_invariantSubring k hgMem)))), by simp [*], ?_, fun a u => ?_⟩
  · rw [mul_inv, mul_inv, mul_inv, ← inv_pow, ← map_inv₀]
    exact mul_mem (intClosure_mono (sup_le_sup_right r _) hi) (mul_mem hPermExpansion (mul_mem (pow_mem hPermExpansion t) (hPiMapsInto _ gi)))
  obtain ⟨q, u⟩ := intClosure_le_awaySubring hMulMem (sup_le (sup_le (ha.trans (awaySubring_le m h0 (le_awaySubring hMulMem) (hInvMemSpan h h0 _ (mul_mem stepFamily htSpec) (mul_comm _ _)))) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨q, u⟩ := ga u
    convert mul_mem (pow_mem (hInvMemSpan _ hNonzero35 _ (mul_mem m (mul_mem stepFamily (pow_mem stepFamily t))) (by ring)) q)
      (awaySubring_le stepFamily hDivNeZero (le_awaySubring hMulMem) (hInvMemSpan ω hDivNeZero _ (mul_mem m htSpec) (by ring)) (hPiMapsZ _ u)) using 1
    rw [map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hNonzero35), RingHom.coe_coe]))
    ((le_sup_left.trans le_intClosure).trans (le_awaySubring hMulMem))) (w u)
  exact ⟨q, by rw [pow_succ', mul_assoc]; exact mul_mem hMulMem u⟩
theorem theta_ne_zero3 (m : y ∈ D.X) (n : W.ζ 1 i ≠ 0) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 := fun e => by
  obtain ⟨j, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  exact (A.hasValue_ratio_theta m z i).discriminant_ne_zero_of_adjoint (div_ne_zero n ((A.reg y m j).1 z).1) (by rw [CompatibleTransport.f, inv_div]; exact h j) (by rw [e, zero_div])
omit A

theorem theorem_of_points_transfer (pt : MixedArithmeticStatement) (sigma_equivariant : transferAcrossDomain) : projectiveValuationBound := fun D C s K W _ H N A p _ v P j d α Q G w k le hG F _ O z hzSpec hHalf ⟨l₁, n₁⟩ => by
  have := Nonempty.intro l₁
  obtain ⟨l₀, hMax⟩ := Finite.exists_max fun l => O.valuation (z (G l))
  have n₀ : z (G l₀) ≠ 0 := fun e => n₁ (by simpa [e] using hMax l₁)
  have i0 : ∀ l, O.valuation (z (G l) / z (G l₀)) ≤ 1 := fun l => by rw [map_div₀]; exact div_le_one_of_le₀ (hMax l) zero_le
  suffices h : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, ¬ O.valuation (z (G l) / z (G l₀)) < 1 from h.imp fun T h => ⟨h.1, fun l m =>
    have e := (i0 l).eq_of_not_lt (h.2 l m)
    ⟨fun u => by simp [u] at e, fun l' => (O.valuation_le_one_iff _).1 (by
      rw [← div_div_div_cancel_right₀ n₀, map_div₀, e, div_one]; exact i0 l')⟩⟩
  obtain ⟨Q', z', hz⟩ := exists_fraction_subring_extension z
  have mem : ∀ b c : Q, z c ≠ 0 → z b / z c ∈ O → b.1 / c.1 ∈ (O.toSubring.comap z').map Q'.subtype := fun b c n u =>
    let ⟨h, e⟩ := hz b c n; ⟨⟨_, h⟩, mem_comap.2 (e ▸ u), rfl⟩
  have := A.fin.1
  have : NumberField K := {}
  let q : K →+* AlgNumbers := (algebraMap K ℂ).codRestrict AlgNumbers fun a => mem_algebraicClosure_iff.2 (isAlgebraic_of_mem_field A a.2)
  let κ := (algebraMap AlgNumbers W.F).comp q
  have hκ : ∀ a : 𝓞 K, κ a = W.κ a := fun a => (A.fin.2.2.2 a _ rfl).symm
  let U := v.V.comap (algebraMap K ℂ)
  have iU : ∀ a : 𝓞 K, (a : K) ∈ U := fun a => mem_valuation_subring_of_integral3 (R := ℤ) a.2 U fun n => by simp
  have hUNeTop : U ≠ ⊤ := fun e => (U.mem_nonunits_iff_or.mp ((comap_valuation_lt_one_iff9 v.V _ (p : K)).mpr (by simpa using v.lt))).elim
    (Nat.cast_ne_zero.mpr P.pr.1.ne_zero) (· (e.ge trivial))
  have := isDiscreteValuationRing_of_ne_top2 U hUNeTop
  let _ : Algebra U W.F := (κ.comp U.subtype).toAlgebra
  let E : Option (_ ⊕ _) → W.F := fun o => o.elim (W.h (W.i j) j 1)⁻¹ (Sum.elim (W.f (W.i j)) fun l => W.π α (W.f l₀ l))
  let B := Algebra.adjoin U (Set.range E)
  have : Algebra.FiniteType U B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range E, rfl⟩)
  have eB : ∀ o, E o ∈ B.toSubring := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have hClosureLe : ∀ T, (∀ o : U, κ o ∈ T) → W.S j ≤ T → (∀ l, W.π α (W.f l₀ l) ∈ T) → B.toSubring ≤ T := fun T a b c => by
    rw [Algebra.adjoin_eq_ring_closure]
    refine closure_le.2 (Set.union_subset (Set.range_subset_iff.2 a) ?_)
    rintro _ ⟨_ | l | l, rfl⟩
    exacts [b (A.S_le_iff.1 le_rfl).2.2, b (A.ratio_mem_baseChart l), c l]
  have hSLeB : W.S j ≤ B.toSubring := A.S_le_iff.2 ⟨⟨fun a => hκ a ▸ B.algebraMap_mem ⟨a, iU a⟩, fun l => eB (some (.inl l))⟩, by
    have := B.algebraMap_mem ⟨(N : K)⁻¹, (v.V.valuation_le_one_iff _).1 (by simp [valuation_level_eq_one P])⟩
    rwa [show algebraMap U W.F _ = κ (N : K)⁻¹ from rfl, map_inv₀, map_natCast] at this, eB none⟩
  have hNonzero35 : (G l₀).1 ≠ 0 := fun e => n₀ (by rw [show G l₀ = 0 from Subtype.ext e, map_zero])
  have g : ∀ l, W.π α (W.f l₀ l) = (G l).1 / (G l₀).1 := fun l => by
    rw [A.action_ratio_eq k, hG, hG, mul_div_mul_left _ _ (left_ne_zero_of_mul (hG l₀ ▸ hNonzero35))]
  have hZetaNeZero : W.ζ 1 l₀ ≠ 0 := fun e => by simpa [CompatibleTransport.f, e, hNonzero35] using g l₀
  have hGen := hClosureLe _ (fun o => by
    obtain ⟨a, b, hab, bi, e⟩ := exists_int_fraction_repr U hUNeTop o.2
    have u := hHalf ⟨_, le (A.integer_mem_baseChart b)⟩ b rfl ((v.V.valuation_eq_one_iff ⟨_, iU b⟩).1 (.of_mul_eq_one ⟨_, bi⟩ (Subtype.ext
      ((map_mul (algebraMap K ℂ) _ _).symm.trans (by rw [mul_inv_cancel₀ hab]; rfl)))))
    rw [e, map_div₀, hκ, hκ]
    exact mem ⟨_, le (A.integer_mem_baseChart a)⟩ ⟨_, le (A.integer_mem_baseChart b)⟩ (fun e => by simp [e] at u) ((O.valuation_le_one_iff _).1 (by
      rw [map_div₀, u, div_one]; exact (O.valuation_le_one_iff _).2 (hzSpec _ (A.integer_mem_baseChart a)))))
    (fun a m => div_one a ▸ mem ⟨a, le m⟩ 1 (by simp) (by simpa using hzSpec ⟨a, le m⟩ m))
    fun l => g l ▸ mem _ _ n₀ ((O.valuation_le_one_iff _).1 (i0 l))
  have hBLeQ : B.toSubring ≤ Q' := fun a m => let ⟨b, _, e⟩ := hGen m; e ▸ b.2
  let r : B →+* O := (z'.comp (inclusion hBLeQ)).codRestrict O fun a =>
    let ⟨b, u, e⟩ := hGen a.2; (congrArg z' (Subtype.ext e : b = inclusion hBLeQ a) ▸ mem_comap.1 u :)
  have hMemMaxIdeal : ∀ l, O.valuation (z (G l) / z (G l₀)) < 1 → (⟨_, eB (some (.inr l))⟩ : B) ∈ (maximalIdeal O).comap r := fun l h =>
    (O.valuation_lt_one_iff _).2 ((congrArg O.valuation ((congrArg z' (Subtype.ext (g l))).trans (hz _ _ n₀).snd)).trans_lt h)
  obtain ⟨x, hx⟩ := exists_point_valuation (O := U) (A := B) K v.V (g := (algebraMap K ℂ).comp U.subtype) ((algebraMap K ℂ).injective.comp Subtype.val_injective)
    (fun a => a.2) (fun a h => (comap_valuation_lt_one_iff9 v.V _ a.1).mp ((U.valuation_lt_one_iff a).mp h)) (fun _ _ h => Subtype.ext (κ.injective (congrArg Subtype.val h)))
    (Ideal.comap_ne_top r (maximalIdeal.isMaximal O).ne_top)
  obtain ⟨σ, y, hy⟩ := (pt D C s K W _ H N A j).1 ⊤ (3 * d ^ 2) B.toSubring x hSLeB (polynomial_action_of_commensurator A k (lowRank_base A P).exists_finite_valuation_conditions (O' := ⊤)
    (S' := closure (Set.range (W.f l₀))) ⟨exists_denom, closure_le.2 (Set.range_subset_iff.2 (A.ratio_mem_invariantSubring dvd_rfl _)), 1, one_mem _, one_ne_zero,
      by rw [inv_one]; exact one_mem _, fun a m => ⟨0, by rw [one_pow, one_mul]; exact le_intClosure (le_sup_right (a := constantLift W.F ⊤) m)⟩⟩ (A.exists_ev_ne_zero j) hZetaNeZero
    (fun l => Subring.subset_closure ⟨l, rfl⟩) ⟨by have := k.1; positivity, dvd_mul_right _ _⟩ (dvd_mul_right _ _) dvd_rfl hSLeB
    (map_le_iff_le_comap.2 (closure_le.2 (Set.range_subset_iff.2 fun l => eB (some (.inr l)))))
    (hClosureLe _ (fun o => constantLift_le_invariantSubring (algebraMap_mem5 (O := ⊤) trivial)) (A.baseChart_le_invariantSubring (dvd_mul_right _ _)) fun l => A.action_mem_invariantSubring k (A.ratio_mem_invariantSubring dvd_rfl _ l))
    ((hClosureLe _ (fun o => le_sup_right (b := constantLift W.F ⊤) (algebraMap_mem5 trivial)) (le_sup_left.trans le_sup_left) fun l =>
      (le_sup_right.trans le_sup_left : W.pS α _ ≤ _) ⟨_, Subring.subset_closure (Set.mem_range_self l), rfl⟩).trans le_intClosure))
  have m := translate_mem_domain k hy.mem_hom_iff_intertwines
  have ev := fun l => (A.pull d α k y hy.mem_hom_iff_intertwines _ _).1 (hy ⟨_, eB (some (.inr l))⟩)
  have t0 := theta_ne_zero3 A m hZetaNeZero fun l => (ev l).mem_hom_iff_intertwines
  have hEvalEq : ∀ l, x ⟨_, eB (some (.inr l))⟩ = σ (_ / _) := fun l => σ.symm_apply_eq.1 ((ev l).model_hom_ext_of_projection (A.hasValue_ratio_theta m t0 l))
  obtain hx | ⟨hFix19, hx⟩ := hx
  · obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator _ m
    exact ⟨T, hT, fun l a b => u (Finset.prod_eq_zero a (by simpa [t0] using (hEvalEq l).symm.trans (hx _ (hMemMaxIdeal l b))))⟩
  have fx : ∀ o : U, σ o.1 = o.1 := fun o =>
    (σ.symm_apply_eq.1 ((hy ⟨_, B.algebraMap_mem o⟩).model_hom_ext_of_projection (A.eval_apply2 hy.mem_hom_iff_intertwines (q o)))).symm.trans (hFix19 o)
  have fx : Invariant2 K σ := fun a u => (U.mem_or_inv_mem ⟨a, u⟩).elim (fun h => fx ⟨_, h⟩) fun h =>
    inv_injective ((map_inv₀ σ a).symm.trans (fx ⟨_, h⟩))
  obtain ⟨y', u, mk, -⟩ := exists_galois_lift2 A fx hy.mem_hom_iff_intertwines
  obtain ⟨Ψ, t⟩ := A.act σ y y' u fx mk
  obtain ⟨ε, hε⟩ := exists_evalHom_to_valuation (S := W.S j) (y := y') v fun a b => ⟨_, (hx ⟨a, hSLeB b⟩).1, by
    have := (t.lv 3 exists_denom a).2 (A.baseChart_le_invariantSubring dvd_rfl b) y y' u _ mk sameValueAt_refl (hy ⟨a, hSLeB b⟩)
    rw [show Ψ a = a from S_le_eqLocus A fx t b] at this
    exact σ.apply_symm_apply (x _) ▸ this⟩
  obtain ⟨_, u', mk', cg⟩ := exists_galois_lift2 A fx m
  obtain ⟨β, hBeta, -, rfl⟩ := (sigma_equivariant D C σ d α y y' u k mk).1 _ u' mk'
  obtain ⟨i, -, -, hiProp, T, hT, hu⟩ := P.rowSchedule d β y' hBeta ⟨_, A.selectCoordinateBlock hε⟩
  obtain ⟨-, -, c, c0, e⟩ := (C.ex 3 σ three_pos dvd_rfl (fx _ A.fin.2.1)).2 _ _ _ mk' cg
  refine ⟨T, hT, fun l a b => (hu l a).not_lt (((map_mul _ _ _).trans_le (mul_le_of_le_one_right'
    ((v.V.valuation_le_one_iff _).2 (hiProp l₀)))).trans_lt ((hx _).2 (hMemMaxIdeal l b)) |>.trans_eq' (congrArg _ ?_))⟩
  have := (map_ne_zero σ).2 t0
  rw [hEvalEq, congrFun e l, congrFun e l₀, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end PureShimura2.extendLie.ExtendStep
