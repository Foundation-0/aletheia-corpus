/- Reading edition
Combines valuation estimates with local product expansion data to show that suitable
automorphisms fixing generators yield centralizer elements, then derives an étale lifting
statement under localization.
-/

import P.Shimura.R.ReductionStepStatements
import P.PureShimura.F.FactorialPowerBound

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.LocalExpansionGalois
section
open MvPolynomial PureShimura2.H.SpecializationSeparation PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2 Siegel2.FrobeniusProjectiveFiltration
open Siegel2.F (embed2)
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : BoxOutputIndex C ζ m l Y} {I : BoundedIndexData C m'} {p : Vec2 D.n ℝ} {Ψ psiWithZero : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem HasLocalProductExpansion.hMax2 (S : HasLocalProductExpansion Λ I.c₀ p Ψ t N e M ν a i J T u V) (theta_values_galois_transform : GaloisConjugationStatement) (pairModel_property : KummerInertiaRootGeneration) (pu : DifferenceCoefficientValuationBound) (key_lemma_holds : PureShimura2.N.InertiaAutomorphismRoot)
    {x} {k : ComplexSubfield} [NumberField k] {y : Fin m' → k} {v} {P NF j : ℕ} (loc : FieldInequalityAt I ζ x fun i => y i)
    (isActiveSlot : MixedShimura3.eligible C (x false) v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (hYMem15 : ∀ i, (y i : ℂ) ∈ O)
    (hValPow6 : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (hValPi2 : O.valuation π < 1)
    (hMax2 : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (hValEq31 : O.valuation (y I.z) = O.valuation π ^ j) (exists_kernel_factorization : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, embed2 (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (hLeMul3 : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (hValOne18 : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (intPolyEval T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : BoundedRepresentation Λ F) (ev : integralHull ξ →+* ℂ) (gt : G.IsSpecialization3 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ integralHull ξ)
    (φ : integralHull T →+* F) (g : Λ.G) (hAtZero3 : ∀ x, φ x ∈ integralHull ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (hCombined3 : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (hConstraint : ∀ x, val φ (ν * V x) = ν * Λ.slotDegree g (G.U false) x) : ∃ s : Finset (integralHull ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.slotDegree g (G.U false) a) → fiberTranslationCentralizer Λ (gatherAt l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have hDivisorSpec := isUnit_of_dvd2 (dvd_mul_right _ _) hValOne18
  have hNuNeZero := nz (isUnit_of_dvd2 (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have hJNeZero : j ≠ 0 := by rintro rfl; exact exists_kernel_factorization (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : integralHull T →+* ℂ, ∀ b ∈ integralHull T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ hAtZero3), fun b h => by
    rw [val_of_cleared_denominator _ h, val_of_cleared_denominator φ h, val_of_cleared_denominator ev (hAtZero3 _)]; rfl⟩
  have hQMem : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : integralHull T, q b ∈ O := fun O h b => by
    rw [← val_coe, hq _ b.2, val_coe]
    exact mem_integral_hull_iff.1 (val_mem_adjoin_of_mem ev (var_mem_integral_hull ξ) (hAtZero3 b) (hAtZero3 b)) O fun i => hy i ▸ h i
  have hQAlgebraic : ∀ b : integralHull T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((mem_all_valuation_iff_integral (algebraMap ℚ ℂ)).2 fun O h => hQMem O (fun i =>
    (mem_all_valuation_iff_integral (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have hValPowEqY : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (var_mem_integral_hull T _), ← hy, ← f1, val_of_cleared_denominator φ (var_mem_integral_hull T _), valuation_pow2 ev (hAtZero3 _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← hValPowEqY, h, zero_pow S.e0.ne'])
  have hValMulNEq : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.mul_mem_integralHull h), hCombined3 ψ h, val_mul52 ev (natCast_mem _ _) (var_mem_integral_hull ξ _), val_natCast2, hy]
  have hValEvMulNu : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [val_mul52 ev (natCast_mem _ _) (mU z), val_natCast2, gt]
  have hValQMulNu : ∀ z, val q (ν * V z) = ν * Λ.slotDegree g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.v_spec z).2, hConstraint]; exact hValEvMulNu _
  obtain ⟨W, hW⟩ := hermitianDomain2 (integralHull T).subtype Subtype.val_injective q O (hQMem O hYMem15)
  have lt : ∀ b ∈ integralHull T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => val_of_cleared_denominator q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (val_natCast2 q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨hQMem O hYMem15 b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, hValPowEqY, hValEq31]; exact pow_lt_one₀ zero_le' hValPi2 hJNeZero)) hValOne18 fun ψ h => ⟨(hValPow6 ψ h).1, by
        rw [hValMulNEq ψ h, map_mul, hDivisorSpec, one_mul, (hValPow6 ψ h).2, ← hValPowEqY, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.pow_eq_of_valuation_lt_one (y := y) (z := z) pu (fun r => (hW ⟨_, var_mem_integral_hull T r⟩).1)
    (S.exists_poly_derivation_extends key_lemma_holds (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un hLeMul3) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.hPairEq ι (S.fixes_tower_of_fixes_up ι (alg_equiv_fixes_var ι)) (val q · = 0) (fun b c d f h => by rw [val_mul52 q c f, h, zero_mul])
      (fun ψ b => (val_sub19 q (map_mem_integralHull S.e0 ι _ (S.mul_mem_integralHull b)) (S.mul_mem_integralHull b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [val_mul52 q (natCast_mem _ _) (S.mul_mem_integralHull b), val_natCast2, hValMulNEq ψ b]
        exact mul_ne_zero (nz hDivisorSpec) (mul_ne_zero (nz hDivisorSpec) (O.valuation.ne_zero_iff.1
          ((hValPow6 ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have hAutAction : ∀ (ι : L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.slotDegree γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.slotDegree (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => eq_of_forall_U_eq Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ hNuNeZero ((hValQMulNu (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, hSigmaSpec⟩ := pairModel_property k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow hJNeZero] at hValEq31; exact z0 (O.valuation.zero_iff.1 hValEq31)) hValPi2 hMax2 hValEq31 exists_kernel_factorization hLeMul3 hValPowEqY
  obtain ⟨ι₀, h₀⟩ := powAct S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (up_mem_adjoin r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.act2 (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.mul_mem_integralHull b)).symm.trans (by
    rw [hValMulNEq ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have hSigmaFixZeta : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := theta_values_galois_transform D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 hSigmaFixZeta fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.is_galois_of_algebraic_alg_closed σ _ _ w hSigmaFixZeta mk
  have e₀ := hAutAction ι₀ γ₀ h a₀ fun z => (h₀ _ (S.v_spec z).2).symm.trans (by
    rw [hValQMulNu, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (map_mem_integralHull S.e0 ι₀ b c) c)).2 (by
    rw [val_sub19 q (map_mem_integralHull S.e0 ι₀ b c) c, ← h₀ b c, val_of_cleared_denominator q c]; exact s1 _ (hQAlgebraic _) (hQMem O hYMem15 _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, fiberTranslationCentralizer Λ (gatherAt l v) (g * z.2 * g⁻¹) := fun z hz => by
    have hOneMem := fun ι => mem_integralHull_of_pow_mem (T := T) S.e0 (S.ratio_pow_card_eq_one ι ▸ one_mem _)
    have one := ((valuation_pow2 q (hOneMem z.1) _).symm.trans (congrArg _ (S.ratio_pow_card_eq_one z.1))).trans (val_one2 q)
    obtain ⟨c, hc⟩ := hSigmaSpec (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← val_mul52 q (hOneMem ι₀) (var_mem_integral_hull T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (var_mem_integral_hull T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (hOneMem _) _) (pow_mem (hOneMem _) _))).2 (by
      rw [val_sub19 q (pow_mem (hOneMem _) _) (pow_mem (hOneMem _) _), valuation_pow2 q (hOneMem _), valuation_pow2 q (hOneMem _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (commute_gather_of_same_value (isActiveSlot σ w mk l lp.pos)).pow_left c⟩
  have := (isTranscendenceBasis_up S.e0 S.bas).isAlgebraic_field
  have := PureShimura2.N.twoVarietyResultProof (K := baseKernel (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨isLocallyConstant_galois_apply (K := baseKernel (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.slotDegree γ V z) ∧ ¬ fiberTranslationCentralizer Λ (gatherAt l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.slotDegree γ V z) ∧ ¬ fiberTranslationCentralizer Λ (gatherAt l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : integralHull T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => PureShimura2.N.isLocallyConstant_eval b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, hAtZero3 b⟩, fun τ γ b c d => by_contra fun hContradiction => ?_⟩
  obtain ⟨ι, hι⟩ := powAct S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ integralHull T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.act2 (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (map_mem_integralHull S.e0 ι _ (S.mul_mem_integralHull h)), hq _ (S.mul_mem_integralHull h), hι _ (S.mul_mem_integralHull h), hCombined3 ψ h, map_mul, map_natCast, b])
  have e' := hAutAction ι γ' γ a' fun z => by
    rw [hq _ (map_mem_integralHull S.e0 ι _ (S.v_spec z).2), hι _ (S.v_spec z).2, hConstraint, map_mul, map_natCast, BoxOutputIndex.slotDegree, d]; exact hValEvMulNu _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ hContradiction⟩)
  have hImageMem := map_mem_integralHull S.e0 ι _ z.2
  refine f ((lt _ (sub_mem hImageMem z.2)).2 ?_)
  rw [hq _ (sub_mem hImageMem z.2), val_sub19 φ hImageMem z.2, hι _ z.2, val_coe]
  exact c _ (Finset.mem_image_of_mem _ hz)
end
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H.HeightBoundedAlgebraics PureShimura2.H.SpecializationSeparation PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness
open Siegel2.F (embed2)

theorem flattenMatrix {k : ComplexSubfield} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2 O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2] at this
  simpa using this

open Classical in
theorem _root_.MixedShimura3.R.jacobson_etale_lifts_localize (theta_values_galois_transform : GaloisConjugationStatement) (hm : SlotPermutationRigidity) (free : explicitStabilizerConstants) (pairModel_property : KummerInertiaRootGeneration) (pu : DifferenceCoefficientValuationBound) (key_lemma_holds : PureShimura2.N.InertiaAutomorphismRoot) : MixedShimura3.R.jacobsonEtaleLiftsUnderLocalization := by
  intro D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp hPAux e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = psiWithZero
  intro hb
  have h0 : Ψ ⊆ psiWithZero := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ integralHull t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := exists_poly_eval_eq_zero (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, hKerGenerated⟩ := IsNoetherian.noetherian (RingHom.ker (intPolyEval (Subtype.val : psiWithZero → K)))
  choose sz hSz2 using exists_productCoeff_bound (τ := psiWithZero)
  obtain ⟨freeBound, fr⟩ := free D C ζ hz m₀
  have x1 := (Height3.encodedChartWitness.const e).mul Height3.encodedChartWitness.id2
  have hEMulSq := x1.mul Height3.encodedChartWitness.id2
  have hQuadraticSum := (hEMulSq.add Height3.encodedChartWitness.id2).add (Height3.encodedChartWitness.const (c1 + N * M + 1))
  have hOneLeZ2 := ((polyGrowth_combinedBound (polyGrowth_combinedBound hQuadraticSum)).add (Height3.encodedChartWitness.const 1)).add (pow_const3 2 ((pow_const3 (Fintype.card (Fin (C.r 3)))
    ((Height3.encodedChartWitness.const (n ^ n)).mul hQuadraticSum)).mul hQuadraticSum))
  have hMZeroMul := (Height3.encodedChartWitness.const m₀).mul Height3.encodedChartWitness.id2
  obtain ⟨degreeBound, h4⟩ := (((Height3.encodedChartWitness.const (N * M)).add (pow_const3 freeBound Height3.encodedChartWitness.id2)).add (x1.add (hEMulSq.mul hEMulSq))).add
    ((hMZeroMul.mul hMZeroMul).mul (((hOneLeZ2.mul hOneLeZ2).mul (hOneLeZ2.mul hOneLeZ2)).add ((hOneLeZ2.add (Height3.encodedChartWitness.const 1)).mul hOneLeZ2)))
  refine ⟨degreeBound + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y P 𝒬 tow hI ht' loc hLocalAux z0 r1 r2 hRelation hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl hLambda => ?_⟩⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, hEmbeddingSpec, mon, tr⟩ := chart2 ht j fun r => e * Nat.card Λ.G * a (t r)
  have hMNeZero : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ hMNeZero
  have ju : ∀ o, J (i (b o) / M) = zetaThetaCoord C ζ I.c₀ p o := fun o => by
    rw [map_div₀, hEmbeddingSpec, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := exists_bounded_poly_lift Λ hp p0 J fun c => ju (some c)
  have hGroupCardLe : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have hScaledCardMulLe : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e hGroupCardLe) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, hRSpec, hRBound⟩ := exists_finset_bounding_root_diffs hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (small_mono31 hq' (by omega)) (small_mono31 hq (by omega)) (mul_pos hPAux M0) (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((diagonalEqualizer.coord3 _).pow _).mul (diagonalEqualizer.coord3 _)).mono (by have := hScaledCardMulLe (ha _ (tow.2.1 r)).le; omega) (by simpa using one_le_two_pow_real _),
        mul_mem (pow_mem (var_mem_adjoin T _) _) (var_mem_adjoin T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show intPolyEval (fun r => i (t r)) = i.comp (intPolyEval t) from RingHom.ext fun f => (map_aeval8 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 hRSpec hRBound
  generalize hDataZ : scaledRootBound (scaledRootBound Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at hRBound
  have S : HasLocalProductExpansion Λ I.c₀ p Ψ t N e M ((N * M) ^ scaledRootBound Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (hRBound _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (intPolyEval T) (((N * M) ^ scaledRootBound Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (hRBound _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, hQAux, hQBound⟩ := exists_poly_with_bounded_lead_coeff hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos hPAux M0) _).ne')
      (sub_ne_zero.2 h)) (boundedAlgebraic_mono this.1 (by omega)) ((indexWeight_le_orbit_card hT this.2).trans (by omega))
    exact ⟨N', hQAux, hQBound, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 neg_one_zpow_mul_self3 using key
  obtain ⟨NF, hAtZero3, f1, f2⟩ := fr l Y Λ hLambda
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos hPAux M0) hAtZero3) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    le_two_pow_of_le_of_exponent_le (mul_le_of_factor_bounds2 (mul_le_of_factor_bounds2 (mul_le_of_factor_bounds2 Nat.lt_two_pow_self.le (le_two_pow_of_le_of_exponent_le f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) freeBound)))
      (mul_le_of_factor_bounds2 (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e hGroupCardLe)) (factorial_le_two_pow_sq3 (hScaledCardMulLe le_rfl))))
      (le_two_pow_of_le_of_exponent_le (prod_le_two_pow_card_mul n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v isActiveSlot => ⟨0, fun valuationIndex O h _ nd hO => ?_⟩⟩
  obtain ⟨coeff2, hCoeffSpec, π, j', hJNeZero, hEmbeddingAux, hScaleLe, hAddBound, hLiftSpec⟩ := hQ valuationIndex h
  rw [← hO] at coeff2 hCoeffSpec hScaleLe hAddBound hLiftSpec
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy hEvalZeroTransfer
  replace hEvalZeroTransfer : ∀ f, productCoeff f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    hEvalZeroTransfer f a ((map_aeval8 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := flattenMatrix hO nd
  have hRightDivisor := isUnit_of_dvd2 (dvd_mul_right _ _) u
  have ub := isUnit_of_dvd2 (dvd_mul_right _ _) hRightDivisor
  have hLeftDivisor := isUnit_of_dvd2 (dvd_mul_left _ _) hRightDivisor
  have hFurtherDivisor := isUnit_of_dvd2 (dvd_mul_right _ _) ub
  have hOneLeZ2 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have hValPowTransfer : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow] at h; exact h
  have hRelationsVanish : ∀ f : MvPolynomial psiWithZero ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (intPolyEval fun ψ : psiWithZero => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (hEvalZeroTransfer (rename (fun ψ : psiWithZero => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : psiWithZero => s ψ) t f ▸ permutation_expansion_mono (hSz2 f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (hKerGenerated.le (Ideal.subset_span hf))))))
      (hKerGenerated.ge hf))
  have hXiAtB : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using hEvalZeroTransfer _ (permutation_expansion_mono (coeffBound_sub (permutation_expansion_mono (poly_bound_X (s (b o))) (Nat.le_add_left 1 M)) (boundedPoly_mul
        (natConst_polyBounded (n := M) Nat.lt_two_pow_self.le) (poly_bound_X (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have hXiAtT : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using hEvalZeroTransfer _ ((((HasPermutationExpansion.X (s (t r))).mono (by omega) le_rfl).sub2 ((((HasPermutationExpansion.X I.z).pow (a (t r))).mul
        (HasPermutationExpansion.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using twice_last_radius_le_twice_total (a := 1) (b := P) (by omega))) (by simp [hRelation])
  have hVMem : ∀ z, V z ∈ integralHull fun o => i (b o) / M := fun z => map_mem_integralHull_of_gens (.id L)
    (fun c => var_mem_integral_hull (fun o => i (b o) / M) (some c)) (mem_integral_hull_iff_integral.2 ⟨q', hq'.1, (hV z).2⟩)
  have hXiZNeZero : ξ I.z ≠ 0 := fun h => hOneLeZ2 ((hy _).symm.trans (by rw [h, val_zero2]))
  obtain ⟨φ, g, hPhiSpec, g1, g2, hPhiComp, hGComp⟩ := S.point2 tr h0 (fun o => ⟨(hb o).1, hu o⟩) hVMem G ok hXiZNeZero hRelationsVanish hXiAtB hXiAtT
  obtain ⟨q'', V', hq'', hV'⟩ := exists_bounded_poly_lift Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.hMax2 theta_values_galois_transform pairModel_property pu key_lemma_holds loc isActiveSlot lp hOneLeZ2 coeff2 (fun ψ h => ⟨(hCoeffSpec ψ h).1.le, hValPowTransfer (hCoeffSpec ψ h).2⟩) ((Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O _ _).1 hScaleLe)
    (fun z h c => (Siegel2.ValuationGaloisDescent.comap_valuation_le_iff14 O _ _ _).1 (hAddBound ⟨z, h⟩ ((Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O _ _).2 c))) (hValPowTransfer hLiftSpec)
    (Nat.not_dvd_of_pos_of_lt hJNeZero (by omega)) (fun O => f2 p hp _ O p0) ?_ (isUnit_of_dvd2 (dvd_mul_right _ _) hLeftDivisor) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g hPhiSpec g1 g2 hPhiComp hGComp
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, hFurtherDivisor, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, isUnit_of_dvd2 (dvd_mul_right _ _) hFurtherDivisor, isUnit_of_dvd2 (dvd_mul_left _ _) hLeftDivisor, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := neg_one_zpow_mul_self3 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ isUnit_of_dvd2 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact map_mem_integralHull_of_gens (.id F) (fun c => var_mem_integral_hull ξ _) (mem_integral_hull_iff_integral.2 ⟨q'', hq''.1, (hV' z).2⟩)

end PureShimura2.H.LocalExpansionGalois
