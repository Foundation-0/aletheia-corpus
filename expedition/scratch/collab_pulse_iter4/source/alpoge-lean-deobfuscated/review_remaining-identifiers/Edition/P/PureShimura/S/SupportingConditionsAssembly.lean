/- Reading edition
Combines étale coordinate ring properties, projection inputs, square zero lifting and
further hypotheses to establish the supporting conditions statement.
-/

import P.PureShimura.C.ChartAlgebraLiftingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ArithmeticComputability
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport IsLocalRing
open Subring (inclusion)
open matrixSubring2 (EquivariantBasisChanges natSmulCancels)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : Place2 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.GaussianFiltrationData v M R} {δ' : W.GaussianFiltrationData v M' R'} {a : GaussianRayAgreement v C s M} {b : GaussianRayAgreement v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : Vec2 D.n ℝ} {α : SquareMatrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem hLowerBound6 (etale_coordinate_ring_properties : EtaleCoordinateProperties) (torsion_bound_of_projection_inputs : UniversalLiftExists) (hElim2 : HenselianLifting) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (pushout_with_derivations_exists : PushoutProperties) : ConjugateSubvarietyExistence := by
  intro D C s K W l H N A p hp v P r m c 𝔱 den M cp a ⟨R, _, δ, ι, h⟩ U hU x y hy E n b g t u
  haveI := residueField_isAlgClosed4 v.V
  choose g₀ e₀ using fun l => h.cp.2.2.1 (g l)
  have hUnitIff : ∀ z : a.R →+* v.V, IsUnit (∑ l, b l * z (g l)) ↔ ∑ l, residue _ (b l) * residue _ (z (ι (g₀ l))) ≠ 0 := fun z => by
    simp only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, fun l => residue_eq_of_p_dvd_sub (dvd_map_sub z (e₀ l))]
  have t := heightBound_of h t
  have hBasic := lam_etale A etale_coordinate_ring_properties δ
  obtain ⟨Q, _, η, η', cm, -, e, -, un, -⟩ := pushout_with_derivations_exists δ.S (MvPolynomial (Fin n) δ.S) R MvPolynomial.C δ.lam
  have hComp : ∀ (ζ : Q →+* ResidueField v.V) (z : a.R →+* v.V) (ε : δ.S →+* v.V), ζ.comp η = (residue _).comp (eval₂Hom ε b) →
      ζ.comp η' = (residue _).comp (z.comp ι) → (ζ (∑ l, η (X l) * η' (g₀ l)) ≠ 0 ↔ IsUnit (∑ l, b l * z (g l))) := fun ζ z ε e e' => by
    have e : ∀ q, ζ (η q) = _ := RingHom.congr_fun e
    have e' : ∀ q, ζ (η' q) = _ := RingHom.congr_fun e'
    simp only [hUnitIff, map_sum, map_mul, e, e', RingHom.comp_apply, eval₂Hom_X']
  obtain ⟨ζ, hZetaComp2, hZetaUnique⟩ := un _ ((residue _).comp (eval₂Hom ((x.comp ι).comp δ.lam) b)) ((residue _).comp (x.comp ι))
    (RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨β, hBeta, hBetaLift⟩ := (cast_val_of_dvd _ Unit (fun _ => Q) (fun _ => η) fun _ => e hBasic).1 () _ (RingHom.ker ζ) (RingHom.ker_isPrime ζ)
    ((hComp ζ x _ hZetaComp2 hZetaUnique).2 u)
  obtain ⟨lv, le, k, hkInt, hkVal, hkLe, op⟩ := δ.hModLoc.exists_finite_valuation_conditions
  have hkMem : k ∈ W.B v.V.toSubring (3 * M) (W.i δ.j) :=
    (op 1 (one_mem _)).elim fun n u => ⟨hkInt, IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)⟩
  obtain ⟨G, ArithmeticPeriodModelExists, hGVal⟩ := P.zeta_statement _ _ lv k hkMem
  have ch : ∀ {y} {ε : δ.S →+* v.V}, W.CoordinateFamily y (flattenMatrix v ε) → LocalAlgebraicChart v C (W.i δ.j) y := fun t => A.selectCoordinateBlock (ε := RingHom.comp _ (inclusion δ.hModLoc.le)) (t.upper_companion δ.hModLoc.le)
  have key : ∃ (n : ℕ) (f : _), Control v C (3 * M) (W.i δ.j) f ∧ ∀ y (ε : δ.S →+* v.V), W.CoordinateFamily y (flattenMatrix v ε) → f y = G y ^ n * eval₂Hom ε b β := by
    clear hBeta hBetaLift
    induction β using MvPolynomial.induction_on with
    | C q =>
      obtain ⟨n, u⟩ := op q q.2
      obtain ⟨f, B, e⟩ := P.zeta_statement _ _ lv _ ⟨mul_mem (pow_mem hkInt _) (le q.2), u⟩
      exact ⟨n + 1, f, B, fun y ε t => by
        rw [eval₂Hom_C]; exact (e y t.mem_hom_iff_intertwines (ch t).2.1).model_hom_ext_of_projection (((hGVal y t.mem_hom_iff_intertwines (ch t).2.1).pow _).mul (t q))⟩
    | add q q' i i' =>
      obtain ⟨n, f, B, e⟩ := i
      obtain ⟨n', f', B', e'⟩ := i'
      exact ⟨n + n', _, (isLinearApproach_add_mul (isLinearApproach_add_mul B (isLinearApproach_pow ArithmeticPeriodModelExists n')).2 (isLinearApproach_add_mul B' (isLinearApproach_pow ArithmeticPeriodModelExists n)).2).1, fun y ε t => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e y ε t, e' y ε t, map_add]; push_cast; ring⟩
    | mul_X q l i =>
      obtain ⟨n, f, B, e⟩ := i
      exact ⟨n, _, (isLinearApproach_add_mul B (isLinearApproach_const2 (b l))).2, fun y ε t => by
        simp only [Pi.mul_apply, e y ε t, map_mul, eval₂Hom_X']; push_cast; ring⟩
  obtain ⟨n', f, hf, hfVal⟩ := key
  have hExistsY : ∃ y ∈ D.subspaceSlice U c, LocalAlgebraicChart v C (W.i δ.j) y ∧ v.V.valuation ((f * G) y) = 1 := by
    have c := ch (ε := (x.comp ι).comp δ.lam) t
    obtain ⟨z, hzMem, hzVal⟩ := (mem_preimageSubring_iff c.1).1 (inv_mem_of_isIntegral (intClosure_chart_le_preimage A c hkMem.2) (intClosure_mono (sup_le (le_preimageSubring_of_evalHom (ε := (x.comp ι).comp δ.lam) t) (constantLift_le_preimage A c.1)) hkLe))
    have g1 := valuation_eq_one_of_mul_left (ArithmeticPeriodModelExists.1 y c) hzMem (by rw [((hGVal y c.1 c.2.1).mul hzVal).model_hom_ext_of_projection (mul_inv_cancel₀ hkVal ▸ consistentBlockSum_one c.1), map_one])
    refine ⟨y, hy, c, ?_⟩
    rw [Pi.mul_apply, hfVal y ((x.comp ι).comp δ.lam) t, map_mul, map_mul, map_pow, g1, residue_ne_zero_iff_valuation_eq_one2.1 fun w => hBeta ((RingHom.congr_fun hZetaComp2 β).trans w)]
    simp
  have hValEq := (isLinearApproach_add_mul hf ArithmeticPeriodModelExists).2
  obtain ⟨j, α, a1, a2, a3, hAlpha, c', w⟩ := den M cp U hU _ _ _ hValEq hValEq (fun _ => rfl) hExistsY hExistsY
  have w := valuation_eq_one_of_mul_left (hValEq.1 _ c') (hValEq.1 _ c') w
  have g1 := valuation_eq_one_of_mul_left (ArithmeticPeriodModelExists.1 _ c') (hf.1 _ c') (mul_comm (f _) _ ▸ w)
  obtain ⟨ε, t'⟩ := exists_evalHom_to_valuation (S := δ.S) v fun q u => (op q u).elim fun _ u => (mem_preimageSubring_iff c'.1).1 (mem_of_pow_mul_mem_of_inv_mem hkVal ((mem_preimageSubring_iff c'.1).2
    ⟨_, (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, g1, inv_one]), A.inv2 (hGVal _ c'.1 c'.2.1) fun e => by simp [e] at g1⟩) (intClosure_chart_le_preimage A c' u))
  obtain ⟨ζ', hZetaComp, hZetaEq⟩ := hBetaLift _ ((residue _).comp (eval₂Hom ε b)) (residue_ne_zero_iff_valuation_eq_one2.2 (by
    simpa only [Pi.mul_apply, hfVal _ ε t', map_mul, map_pow, g1, one_pow, one_mul, mul_one] using w))
  obtain ⟨x₁, ⟨rfl, hx1⟩, -⟩ := (hElim2 _ _ _ hBasic).1 v.V ε (ζ'.comp η') (by
    rw [RingHom.comp_assoc, ← cm, ← RingHom.comp_assoc, hZetaComp]; exact RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨x', rfl, E', o⟩ := on torsion_bound_of_projection_inputs P h (x₀ := x₁) t'
  exact ⟨α, x', E', ⟨⟨j, a1⟩, a2, a3, hAlpha⟩, o, (hComp ζ' x' _ hZetaComp hx1.symm).1 hZetaEq⟩

end PureShimura2.extendLie.ArithmeticComputability
