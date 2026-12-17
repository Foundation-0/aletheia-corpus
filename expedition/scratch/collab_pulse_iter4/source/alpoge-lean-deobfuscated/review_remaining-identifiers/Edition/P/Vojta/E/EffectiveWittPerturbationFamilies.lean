/- Reading edition
Constructs Witt perturbation families with zero constant terms and bounded coefficient
weights, then bounds the weight factor by the next growth function.
-/

import P.Vojta.W.WittHeightAlgebraicityHypotheses
import P.Vojta.W.WittPerturbationFiltrations
import P.Vojta.C.CoeffwiseFiltrationFixedPointCopy
import P.Vojta.W.WittHenselLiftAndHomogeneousClearing

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.V.Finite2 ArithmeticCore.V.Lifts3
  ArithmeticCore.V.Lifts3.GeomLift ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement2)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

private theorem exists_perturbed_witt_root (hfix : ApproxFixedPointExists) (hlift : WittHenselLemma)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : ModelRelationsHold 𝓜 I) (hC : HasCoordinateWitnesses 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : VanishesOnIdeal I c) :
    ∃ ρ : CoordinateFamily p Φ (CoordPolynomial (WittCoordinatePolynomial K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (elementWeightBound 𝓜 * indexWeight p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : CoordinateFamily p (Fin s) A) (Θ : WittVector p A)
        (v : CoordinateFamily p Φ A), IsPoint2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : WittMultiIndex fun _ : Fin s => n, t ≤ indexWeight p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (thetaBase2 : WittVector p A) (v' : CoordinateFamily p Φ A),
          IsPoint2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) thetaBase2 v' ∧
          ∀ f, WittCoeffAgreement2 n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, hfbFix, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set wittVars := weightFiltration p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have hFMono : Monotone wittVars.F := WittAuxiliary.weightFiltration_monotone _
  set v₀ : CoordinateFamily p Φ (WittCoordinatePolynomial K (m + 1) Φ) := wittVariables p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (WittCoordinatePolynomial K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (WittCoordinatePolynomial K (m + 1) Φ)) (c g) with hcDef5
  have hv₀ : ∀ f, v₀ f ∈ (shiftedFiltration2 wittVars m).F 1 := fun f =>
    (genericWitt_degreeBound (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).of_eq2
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (shiftedFiltration2 wittVars m).F 1 := fun g =>
    shifted_filtration_mono hFMono m zero_le_one (WittAuxiliary.HasWittDegreeBound.constantLift (S := WittCoordinatePolynomial K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (shiftedFiltration2 wittVars m).F 1 := fun i => hv₀ _
  have hDiffMem : v₀ fa - v₀ fa' ∈ (shiftedFiltration2 wittVars m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hPolyEval : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (WittCoordinatePolynomial K (m + 1) Φ)),
      N ∈ (coeffwiseFiltration (shiftedFiltration2 wittVars m) (fun _ : Unit ⊕ Fin s => 0) 0).F (relationDegreeBound 𝓜) →
        ∀ a, WittAuxiliary.HasWittDegreeBound wittVars (relationDegreeBound 𝓜) m (N.coeff a) := fun N hN a => by
    have := (mem_weighted_filtration_iff _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (WittCoordinatePolynomial K (m + 1) Φ) Unit (Fin s) wittVars m (relationDegreeBound 𝓜) t
    (fun _ => rootRelationPoly 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ hfbFix)) hFMono
    (fun _ => hPolyEval _ (model_eval_mem_filtration 𝓜 (shiftedFiltration2 wittVars m) (shifted_filtration_mono hFMono m) hc₀ hT₀ hDiffMem
      (hv₀ hfbFix)))
    (fun _ a ha => relation_mem_variable_ideal 𝓜 _ _ _ _ a ha)
  obtain ⟨η', hFixSpec⟩ := hfix p (WittCoordinatePolynomial K (m + 1) Φ) Unit (Fin s) wittVars m (relationDegreeBound 𝓜) t
    (fun _ => relationPoly2 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) hFMono
    (fun _ => hPolyEval _ (relation_poly_mem_filtration 𝓜 (shiftedFiltration2 wittVars m) (shifted_filtration_mono hFMono m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => mem_chartSpace 𝓜 _ _ _ a ha)
  set baseFamily := wittVariables p (fun _ : Fin s => m + 1) (WittCoordinatePolynomial K (m + 1) Φ) with hCoordDef3
  set wittMap : WittVector p (WittCoordinatePolynomial K (m + 1) Φ) →+*
      WittVector p (CoordPolynomial (WittCoordinatePolynomial K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with hEvalEq53
  set ρ : CoordinateFamily p Φ (CoordPolynomial (WittCoordinatePolynomial K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => rho2 𝓜 (wittMap ∘ c₀)
    (fun i => wittMap (v₀ (𝓜.fr 𝓜.root i))) (wittMap (v₀ fa - v₀ fa')) (wittMap (v₀ fb)) (wittMap ∘ v₀) baseFamily
    (η ()) (η' ()) f
    with hRhoDef2
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := coeffwiseFiltration wittVars (perturbationWeight p : CoordIndex (fun _ : Fin s => m + 1) → ℕ) (2 * (relationDegreeBound 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := weightedFiltration_mono3 hFMono _ _
    have hC' : ∀ {w γ'}, w ∈ (shiftedFiltration2 wittVars m).F γ' → wittMap w ∈ (shiftedFiltration2 Ψ m).F γ' := fun hw j hj => by
      change (wittMap _).coeff j ∈ Ψ.F _
      rw [hEvalEq53, WittVector.map_coeff]; exact C_mem_filtration _ _ (hw j hj)
    have hUnitCoordMem : ∀ i, baseFamily i ∈ (shiftedFiltration2 Ψ m).F 0 := fun i j hj => by
      have h : (baseFamily i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [hCoordDef3, wittVariables, hj]
      change (baseFamily i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact X_mem_coeffwiseFiltration hFMono _ (by positivity) _
    have hZetaCoeff : ∀ ζ : CoordinateFamily p Unit (CoordPolynomial (WittCoordinatePolynomial K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ wittVars.F (2 * (relationDegreeBound 𝓜 : ℤ) * ∑ k, (slotDegree p J k : ℤ))) →
          ζ () ∈ (shiftedFiltration2 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (slotDegree p J k : ℤ)) = (Finsupp.weight (perturbationWeight p) J : ℤ) := by
        rw [← sum_slotDegree_eq_weight, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have hRhoMem : ∀ f, ρ f ∈ (shiftedFiltration2 Ψ m).F (1 + (liftedTotalDegree (𝓜.el f) + 1)) := fun f =>
      model_value_mem_filtration 𝓜 (shiftedFiltration2 Ψ m) (shifted_filtration_mono hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' hDiffMem)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) hUnitCoordMem (hZetaCoeff η fun j hj => (hη () j hj).2.1)
        (hZetaCoeff η' fun j hj => (hFixSpec () j hj).2.1) f
    set G := wittWeightFiltration p (WittCoordinatePolynomial K (m + 1) Φ) (Fin s) (m + 1) with hGDef
    have htop : ∀ w, w ∈ (shiftedFiltration2 (p := p) G m).F 0 := fun w j _ => by
      simpa using witt_polynomial_expansion (w.coeff j)
    set shiftedFiltration := filtrationIdeal (shiftedFiltration2 G m) htop (-1)
    have hUnitCoordShifted : ∀ i, baseFamily i ∈ shiftedFiltration := fun i j hj => coeff_wittVariables_mem i hj
    have hZetaLow2 : ∀ ζ : CoordinateFamily p Unit (CoordPolynomial (WittCoordinatePolynomial K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ weightAtLeast p (fun _ : Fin s => m + 1) (WittCoordinatePolynomial K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ shiftedFiltration := fun ζ h j hj => mem_shiftedFiltration (h j hj)
    have hRhoShifted : ∀ f, ρ f ∈ shiftedFiltration := fun f => relation_mem_ideal 𝓜 shiftedFiltration _ _ _ _ _ hUnitCoordShifted
      (hZetaLow2 η fun j hj => (hη () j hj).1) (hZetaLow2 η' fun j hj => (hFixSpec () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (perturbationWeight p) a := by
      have h1 := hRhoShifted f j hj'
      have h2 : (ρ f).coeff j ∈ (WittAuxiliary.weightFiltration2 (WittCoordinatePolynomial K (m + 1) Φ) fun v : CoordIndex (fun _ : Fin s => m + 1) =>
          -(perturbationWeight p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [hGDef, wittWeightFiltration] using h1
      exact (WittAuxiliary.mem_negWeightFiltration_iff_order).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hIndexJ : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hIndexJ]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (perturbationWeight p) J : ℤ) := by
        exact_mod_cast hG J hIndexJ
      have hWeightLeSup : (liftedTotalDegree (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => liftedTotalDegree (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => liftedTotalDegree (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          wittVars.F ((elementWeightBound 𝓜 * Finsupp.weight (perturbationWeight p) J : ℕ) : ℤ) := by
        refine hFMono ?_ (hRhoMem f j hj' J)
        push_cast at hw ⊢
        simp only [elementWeightBound]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (liftedTotalDegree (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (liftedTotalDegree (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => liftedTotalDegree (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (perturbationWeight p) J : ℤ))
        nlinarith
      have hMemSupport := (WittAuxiliary.mem_weightFiltration_iff_degree (w := scaledCoordWeight p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [weightAtMost, mem_restrictSupport_iff]
      intro a ha
      have h1 := hMemSupport a (Finset.mem_coe.1 ha)
      have h2 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := indexWeight_mul_pow_eq_pPowWeight (p := p) J
      have hind : indicatorWeight2 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [indicatorWeight2]
      rw [hind] at h2
      change indexWeight p 1 a ≤ (elementWeightBound 𝓜 : ℝ) * indexWeight p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (scaledCoordWeight p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          elementWeightBound 𝓜 * (Finsupp.weight (perturbationWeight p) J : ℝ) := by exact_mod_cast h1
      have h5 : indexWeight p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((elementWeightBound 𝓜 : ℝ) * indexWeight p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set mappedCoeffs : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hCombinedEq2
    set evalHom : WittCoordinatePolynomial K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with hEvalDef8
    set E : (CoordPolynomial (WittCoordinatePolynomial K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom evalHom fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hOffsetProp : VanishesOnIdeal I mappedCoeffs := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, hInvAux, -, -⟩ := hH (WittVector p A) mappedCoeffs T Θ v hOffsetProp hP.1 hP.2.1 hP.2.2
    obtain ⟨hCompat, hb, he⟩ := hC (WittVector p A) mappedCoeffs T Θ v hOffsetProp hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (wittMap w) = WittVector.map evalHom w := fun w =>
      WittVector.ext fun j => by simp [hE, hEvalEq53, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map evalHom (c₀ g) = mappedCoeffs g := fun g =>
      WittVector.ext fun j => by simp [hcDef5, hCombinedEq2, hEvalDef8, WittVector.map_coeff]
    have hTraceV : ∀ f, tr (WittVector.map evalHom (v₀ f)) = tr (v f) := fun f =>
      truncate_map_ev_genericWitt (K := K) (dep := fun _ : Φ => m + 1) v f
    have hTraceUnitCoord : ∀ i, tr (WittVector.map E (baseFamily i)) = tr (ε i) := fun i =>
      eval_witt_variable evalHom ε i
    have hTraceDiff : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, hCompat]
    have hEvalZero : ∀ P ∈ weightAtLeast p (fun _ : Fin s => m + 1) (WittCoordinatePolynomial K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hIndexJ => ?_
      have hWeightBound : (t : ℝ) ≤ indexWeight p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hIndexJ)
      have h0 := hε J hWeightBound
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have hCoeffNilpotent : ∀ x : CoordIndex (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      weight_of_unit_family (K := K) ε hε
    have hNoConst : ∀ P : CoordPolynomial (WittCoordinatePolynomial K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hMemSpanX : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (hCoeffNilpotent x)
      exact mem_nilradical.1 (hle hMemSpanX)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hEtaNilpotent : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine hNoConst _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hWeightZero : indexWeight p 1 (0 : WittMultiIndex fun _ : Fin s => m + 1) = 0 := by simp [indexWeight]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hWeightZero] at h
      linarith
    have hZetaEval : ∀ (ζ : CoordinateFamily p Unit (CoordPolynomial (WittCoordinatePolynomial K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (WittCoordinatePolynomial K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ wittMap (Sum.elim ζ baseFamily) N).coeff j ∈ weightAtLeast p _ (WittCoordinatePolynomial K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp wittMap)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ baseFamily i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ wittMap (Sum.elim ζ baseFamily) N)) = tr 0 :=
          WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hEvalZero _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have hTraceEta : tr (WittVector.map E (η ())) = tr (-v hfbFix * (evalCoeffPoly mappedCoeffs (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - evalCoeffPoly mappedCoeffs T Θ 𝓜.W -
        evalCoeffPoly mappedCoeffs T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [hZetaEval η _ fun j hj => (hη () j hj).2.2, eval_relation_poly]
      simp only [map_mul, map_neg, map_sub, map_add, map_evalCoeffPoly2, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, hTraceV, hTraceUnitCoord, hInvAux, hTraceDiff]
    have hTraceEtaFix : tr (WittVector.map E (η' ())) = tr (-v fb * (evalParamsVars mappedCoeffs (fun i => T i + ε i) 𝓜.dl -
        evalParamsVars mappedCoeffs T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [hZetaEval η' _ fun j hj => (hFixSpec () j hj).2.2, map_eval_substitution]
      simp only [map_mul, map_neg, map_sub, map_add, map_evalParamsVars, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, hTraceV, hTraceUnitCoord, hInvAux]
    have hTraceRho : ∀ f, tr (WittVector.map E (ρ f)) = tr (rho2 𝓜 mappedCoeffs T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [hRhoDef2, map_relation_eval, Function.comp_def, s1, s2, hTraceV, hTraceUnitCoord, hInvAux, map_sub, hTraceDiff]
    obtain ⟨thetaBase2, v', hP', hLift⟩ := perturbed_point_lift 𝓜 hlift m fb hfbFix hP hinv hb he
      (fun i => hCoeffNilpotent ⟨(i, 0), Nat.succ_pos m⟩) hEtaNilpotent hTraceEta hTraceEtaFix
    refine ⟨thetaBase2, v', hP', fun f => ?_⟩
    have h := hLift f
    rw [truncEq_iff] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, hTraceRho]

private theorem lifted_total_degree_le_two_mul {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : UnivariateCoefficientBound g a) : liftedTotalDegree a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem lifted_total_degree_derivative_le_two_mul {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound g a) :
    liftedTotalDegree (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hCoeffNeZero : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hCoeffNeZero
    have h3 := h.1
    omega

private theorem element_weight_bound_le {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : ImportedModel γ s Φ B} (h : ImportedModelSize g 𝓜) : elementWeightBound 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, hDegBound, -⟩ := h
  have he : Finset.univ.sup (fun f => liftedTotalDegree (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => lifted_total_degree_le_two_mul (hDegBound f)
  have hf : relationDegreeBound 𝓜 ≤ 2 * g + 2 := by
    have := lifted_total_degree_le_two_mul hW
    have := lifted_total_degree_derivative_le_two_mul hW
    have := hdl.1
    simp only [relationDegreeBound]
    omega
  simp only [elementWeightBound]
  omega

private theorem six_mul_add_six_le_of_forward_step {a : ℕ} {G G' : ℕ → ℕ} (hG : ForwardStep a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hGLower⟩, hGSpec⟩ := hG
  have hCubeLeG : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hGLower b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (hCubeLeG b)
  have hIterateOneLeNine : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have hSixMulAddLeCube : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := hSixMulAddLeCube
    _ ≤ G g := hCubeLeG g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hIterateOneLeNine
    _ ≤ G' g := hGSpec g

theorem ArithmeticBoundInputs.witt_perturbation_family_of_forward_step : holdsAfterForwardStep WittCoordinatePerturbationBound := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨elementWeightBound 𝓜, (element_weight_bound_le hB).trans (six_mul_add_six_le_of_forward_step hG g),
    exists_perturbed_witt_root approx_fixed_point_exists WittHenselLemma.wittHensel_holds 𝓜 I hH hC⟩

end ArithmeticCore.V.FourPointHypotheses
