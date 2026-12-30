module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.FactorFields

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Taylor AbcNumberFields.V.Four.FactorFields
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcFoundations.JetTheory (Kb)

section FactorFields
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : Model γ s Φ Unit)
  (c : γ → WittVector p (Kb p)) (n : ℕ) (hn : 0 < n)

private theorem fact_irreducible (i : Fin (factorList (baseEquation 𝓜 c)).length) :
    Fact (Irreducible (fieldFactor (Kb p) s n (baseEquation 𝓜 c) hn i)) :=
  ⟨irreducible_fieldFactor (Kb p) s n (baseEquation_monic 𝓜 c) hn i⟩

private abbrev FactorField (i : Fin (factorList (baseEquation 𝓜 c)).length) : Type :=
  AdjoinRoot (fieldFactor (Kb p) s n (baseEquation 𝓜 c) hn i)

private def jetsTo (i : Fin (factorList (baseEquation 𝓜 c)).length) :
    JetPoly (Kb p) s n →ₐ[Kb p] FactorField 𝓜 c n hn i :=
  ((Algebra.ofId (JetField (Kb p) s n) (FactorField 𝓜 c n hn i)).restrictScalars (Kb p)).comp
    (IsScalarTower.toAlgHom (Kb p) (JetPoly (Kb p) s n) (JetField (Kb p) s n))

private def factorCoords (i : Fin (factorList (baseEquation 𝓜 c)).length) :
    Pt p (Fin s) (FactorField 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then jetsTo 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem ev_factorCoords (i : Fin (factorList (baseEquation 𝓜 c)).length) :
    ev (Kb p) (fun _ : Fin s => n) (factorCoords 𝓜 c n hn i) = jetsTo 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, factorCoords, w.2]
    rfl

private theorem jetsTo_injective (i : Fin (factorList (baseEquation 𝓜 c)).length) :
    Function.Injective (jetsTo 𝓜 c n hn i) := by
  have := fact_irreducible 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (JetPoly (Kb p) s n) (JetField (Kb p) s n)
  exact (algebraMap (JetField (Kb p) s n) (FactorField 𝓜 c n hn i)).injective h

private theorem levelMap_factorCoords (i : Fin (factorList (baseEquation 𝓜 c)).length) :
    levelMap (factorCoords 𝓜 c n hn i) = (jetsTo 𝓜 c n hn i).comp (levelZero (Kb p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [levelMap, factorCoords, hn, levelZero, levelZeroVar]

private theorem eval_monicFactor_root (i : Fin (factorList (baseEquation 𝓜 c)).length) :
    ((monicFactor (baseEquation 𝓜 c) i).map
      (levelMap (factorCoords 𝓜 c n hn i) :
        MvPolynomial (Fin s) (Kb p) →+* FactorField 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (levelMap (factorCoords 𝓜 c n hn i) :
      MvPolynomial (Fin s) (Kb p) →+* FactorField 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (toJetField (Kb p) s n hn) := by
    rw [levelMap_factorCoords]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end FactorFields

theorem components_holds : Components := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : baseDenom 𝓜 c = 0
  · refine ⟨0, fun _ => Kb p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' Θ' v' h _ => ?_⟩
    exfalso
    have h0 : (evalAt (paramsOver c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [coeff_zero_evalAt]
      change levelMap T' (baseDenom 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := baseEquation 𝓜 c with hq_def
  have hq : q.Monic := baseEquation_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (fieldFactor (Kb p) s n q hn i)) := fact_irreducible 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (FactorField 𝓜 c n hn i))
      (v : Pt p Φ (FactorField 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        WittPoint 𝓜 p c (factorCoords 𝓜 c n hn i) Θ v := fun i =>
    exists_wittPoint 𝓜 hM hc _ _
      (by
        rw [levelMap_factorCoords, AlgHom.comp_apply]
        intro h0
        have h1 : levelZero (Kb p) s n hn (baseDenom 𝓜 c) = 0 :=
          jetsTo_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (levelZero_injective (Kb p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (baseEquation 𝓜 c).map (levelMap (factorCoords 𝓜 c n hn i) :
            MvPolynomial (Fin s) (Kb p) →+* FactorField 𝓜 c n hn i) =
              (monicFactor q i * cofactor q i).map (levelMap (factorCoords 𝓜 c n hn i) :
                MvPolynomial (Fin s) (Kb p) →+* FactorField 𝓜 c n hn i) by rw [mul_cofactor hq i],
          Polynomial.map_mul, Polynomial.eval_mul, eval_monicFactor_root, zero_mul])
  choose Θ v hΘ0 hpt using hex
  let G : Option (Fin s) → MvPolynomial Φ (Kb p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hsatF : ∀ i, Satisfies I (paramsOver c (FactorField 𝓜 c n hn i)) := fun i =>
    satisfies_comp (WittVector.map (algebraMap (Kb p) (FactorField 𝓜 c n hn i))) hc
  have hval : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (Kb p) (Fin s)).symm (cofactor q i))) =
        ((cofactor q i).map (levelMap (factorCoords 𝓜 c n hn j) :
          MvPolynomial (Fin s) (Kb p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hsatF j) (hpt j).1 (hpt j).2.1 (hpt j).2.2
    have hCa := (hCe _ _ _ _ _ (hsatF j) (hpt j).1 (hpt j).2.1 (hpt j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (factorCoords 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff hCa
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aeval_symm]
    rfl
  refine ⟨(factorList q).length, FactorField 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, factorCoords 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (Kb p) (Fin s)).symm (cofactor q i)),
    fun i => ⟨hpt i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [ev_factorCoords]; exact jetsTo_injective 𝓜 c n hn i
  · refine (totalDegree_aeval_le G hG _).trans ?_
    have hsym := totalDegree_symm_le q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [hq_def, baseEquation, Polynomial.coeff_map]
        exact (totalDegree_evalAt_le _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (Kb p) (Fin s)).symm (monicFactor q i) ≠ 0 := fun h =>
      (monic_monicFactor hq i).ne_zero
        ((optionEquivLeft (Kb p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (Kb p) (Fin s)).symm (cofactor q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monic_monicFactor hq k).ne_zero
        ((optionEquivLeft (Kb p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← mul_cofactor hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hval]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hsatF i) (hpt i).1 (hpt i).2.1 (hpt i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, coeff_zero_evalRoot, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← mul_cofactor hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hΘ0 i, eval_monicFactor_root] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [cofactor, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hΘ0 j]
      exact eval_monicFactor_root 𝓜 c n hn j
  · intro Ω' _ _ T' Θ' v' h hinj
    have hsat' : Satisfies I (paramsOver c Ω') :=
      satisfies_comp (WittVector.map (algebraMap (Kb p) Ω')) hc
    obtain ⟨Θ'', v'', h'', hΘ''0, hv''⟩ := exists_cut 𝓜 hM hc hn h
    let μ : JetField (Kb p) s n →ₐ[Kb p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (JetPoly (Kb p) s n) (JetField (Kb p) s n) x) =
        ev (Kb p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (Kb p) (fun _ : Fin s => n) T').comp (levelZero (Kb p) s n hn) = levelMap T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, levelZero, rename_X, levelMap, aeval_X, ev]
        exact aeval_X _ _
    have hW0 : (q.map (levelMap T' : MvPolynomial (Fin s) (Kb p) →+* Ω')).eval (Θ'.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (coeff_zero_evalRoot c T' Θ' 𝓜.W).symm
    rw [← prod_monicFactor hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hW0
    obtain ⟨i, -, hi⟩ := hW0
    have hcomp : (μ : JetField (Kb p) s n →+* Ω').comp (toJetField (Kb p) s n hn) =
        (levelMap T' : MvPolynomial (Fin s) (Kb p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have hroot : Polynomial.eval₂ (μ : JetField (Kb p) s n →+* Ω') (Θ'.coeff 0)
        (fieldFactor (Kb p) s n q hn i) = 0 := by
      rw [fieldFactor, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (fieldFactor (Kb p) s n q hn i) μ (Θ'.coeff 0) hroot
    have hχj : ∀ x, χ (jetsTo 𝓜 c n hn i x) = ev (Kb p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of hroot
    have hχr : χ (AdjoinRoot.root _) = Θ'.coeff 0 := AdjoinRoot.lift_root hroot
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') ∘
        paramsOver c (FactorField 𝓜 c n hn i) = paramsOver c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') ∘ factorCoords 𝓜 c n hn i =
        cutCoords n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, factorCoords, cutCoords]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hχj, ev]
        exact aeval_X _ _
      · simp [hk]
    have hpush := isPoint_comp 𝓜 (WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω')) (hpt i)
    rw [hP, hT] at hpush
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (Kb p) Ω').injective p
    have hΘeq : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') (Θ i) = Θ'' := by
      refine root_unique (𝓜.W.map (evalAt (paramsOver c Ω') (cutCoords n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hpush.2.1
      · rw [WittVector.map_coeff, hΘ0 i, hΘ''0]
        exact hχr.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hsat' h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hveq : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hΘeq]
      exact hpush.2.2 f
    rw [← hv'' f j hj, ← hveq, WittVector.map_coeff]
    rfl

end AbcNumberFields.V.Four
