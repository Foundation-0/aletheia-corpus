import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.Counting.Curve
import ZilberPink.ModularCurves.Main
import ZilberPink.Modular.Statement
import ZilberPink.Modular.StatementModularTorus
import ZilberPink.Modular.ModularTorusHeights.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction

open MvPolynomial

noncomputable section

theorem trdeg_le_one' {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, hs⟩
    have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    let φ1 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let φ2 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) i1 0)
    have hcomp : φ2 = φ2.comp φ1 := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [φ1, φ2, Function.update_apply]
      · simp [φ1, φ2, Function.update_apply, hj]
    have hle : RingHom.ker φ1 ≤ RingHom.ker φ2 := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have hne : RingHom.ker φ1 ≠ RingHom.ker φ2 := by
      intro h
      have h2 : X i1 ∈ RingHom.ker φ2 := by
        rw [RingHom.mem_ker]
        simp [φ2]
      rw [← h, RingHom.mem_ker] at h2
      simp [φ1, h01] at h2
    have hbot : RingHom.ker φ1 ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker φ1 := by
        rw [RingHom.mem_ker]
        simp [φ1]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime φ1
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ1)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have hQne : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at hQc
      exact hbot hQc.symm
    have := hQ.isMaximal_of_ne_bot hQne
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [hQc] at hm
    exact hne (hm.eq_of_le (RingHom.ker_isPrime φ2).ne_top hle)
  have htr := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at htr
  rw [← htr]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem aevalTower_eq {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem rel_exists' {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (htr : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hne
    apply hcon P hne
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← aevalTower_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [ZilberPinkModularCurves.E.ShearsAndZeroSets.trdeg_two] at h2
  have h3 := h2.trans htr
  norm_num at h3

theorem exists_constant_term_relation_of_relation {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have hdiv : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have hmem' : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have hdeg : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ hdeg H.divX rfl hdiv hmem'
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem exists_constant_term_relation_of_trdeg_le_one {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (htr : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := rel_exists' p htr v F
  obtain ⟨w, G, hw, hG⟩ := exists_constant_term_relation_of_relation p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem evalEval_map' {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem curveElimination_holds : ZilberPinkModular.MixedModularTorusHeights.CurveElimination := by
  intro n k p hp v _ F hF
  have htr := trdeg_le_one' p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := exists_constant_term_relation_of_trdeg_le_one p hp.1 htr v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [evalEval_map', Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem eval_rel {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, evalEval_map', ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem exists_w (hCT : CurveElimination) {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hp : IsModularTorusCurve p) (F : ModularTorusPolynomialRing n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial ZilberPinkModularCurves.Qb, w ≠ 0 ∧
      ∀ P ∈ ModularTorusZeroSet p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases hv : v ∈ NonconstantCoordinates p
  · obtain ⟨w, G, hw, hG⟩ := hCT n k p hp v hv F hF
    refine ⟨w, hw, fun P hP hPF => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [eval_rel, hPF, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : ZilberPinkModularCurves.Qb, (MvPolynomial.X v - MvPolynomial.C a : ModularTorusPolynomialRing n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact hv hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem roots_finite (w : Polynomial ZilberPinkModularCurves.Qb) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap ZilberPinkModularCurves.Qb ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ZilberPinkModularCurves.Qb ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem isAlg_of_root (w : Polynomial ZilberPinkModularCurves.Qb) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := ZilberPinkModularCurves.E.ShearsAndZeroSets.root_in_range w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem FZ_of (hCT : CurveElimination) : FZ := by
  intro n k p hp F hF
  choose w hw hwP using exists_w hCT p hp F hF
  refine ⟨?_, fun P hP hPF v => isAlg_of_root (w v) (hw v) _ (hwP v P hP hPF)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => roots_finite (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem FZ_holds : ZilberPinkModular.MixedModularTorusHeights.FZ := FZ_of curveElimination_holds

theorem projectionHasFiniteFibres_of (hCT : CurveElimination) : ProjectionHasFiniteFibres := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : ZilberPinkModularCurves.Qb, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : ModularTorusPolynomialRing n k) ∉ p := hi
  by_cases hc : ∃ a : ZilberPinkModularCurves.Qb, algebraMap ZilberPinkModularCurves.Qb ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((FZ_of hCT n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ ModularTorusZeroSet p, modularCoordinates₂ P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := hCT n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial ZilberPinkModularCurves.Qb) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap ZilberPinkModularCurves.Qb ℂ) (x i)),
        ZilberPinkModularCurves.E.ShearsAndZeroSets.spec_ne_zero Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [eval_rel, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq hqP using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact hqP j P hP.1 hP.2

theorem projectionHasFiniteFibres_holds : ZilberPinkModular.MixedModularTorusHeights.ProjectionHasFiniteFibres := projectionHasFiniteFibres_of curveElimination_holds

theorem algebraicPoint_restrict_of_mem_VoQ {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ OpenAlgebraicPoints p) :
    ∃ x ∈ ZilberPinkModularCurves.ZeroLocusPoints (pX p), ∀ i : Fin n, algebraMap ZilberPinkModularCurves.Qb ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem contractionNotSpecial_holds : ZilberPinkModular.MixedModularTorusHeights.ContractionNotSpecial := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, hne⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := algebraicPoint_restrict_of_mem_VoQ p P hP
    exact ⟨x, hx, by rw [hxP]; exact hne⟩
  · obtain ⟨P, hP, hne⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := algebraicPoint_restrict_of_mem_VoQ p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact hne⟩

theorem constantCoordsGiveEmptySet_holds : ZilberPinkModular.MixedModularTorusHeights.ConstantCoordsGiveEmptySet := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : ZilberPinkModularCurves.Qb,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : ModularTorusPolynomialRing n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ OpenAlgebraicPoints p, ∀ i, P (Sum.inl i) = algebraMap ZilberPinkModularCurves.Qb ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap ZilberPinkModularCurves.Qb ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ ModularTorusZeroSet p, ∀ i, P (Sum.inl i) = algebraMap ZilberPinkModularCurves.Qb ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold ZilberPinkModularCurves.IsSpecialPair at hc1
  split_ifs at hc1 with hii
  · rw [show modularCoordinates₂ P i = algebraMap ZilberPinkModularCurves.Qb ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', hne⟩ := hp.1 i _ hc1
    exact hne (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show modularCoordinates₂ P i = algebraMap ZilberPinkModularCurves.Qb ℂ (a i) from hG P hP i,
      show modularCoordinates₂ P i' = algebraMap ZilberPinkModularCurves.Qb ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', hne⟩ := hp.2.1 i i' N hii
    apply hne
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem conditionalMM_holds : ZilberPinkModular.MixedModularTorusHeights.MainStatementOfContractionSteps := by
  intro hZP hcon hns himg exists_place_above₆ hconst A B hA hU n k p hp hnsg
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ NonconstantCoordinates p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := hZP A B hA hU ZilberPinkModularCurves.Qb n (pX p) hprime hdim (hns n k p hnsg)
    refine (hfin.biUnion (t := fun x => {P | P ∈ ModularTorusZeroSet p ∧ modularCoordinates₂ P = x})
      (fun x _ => exists_place_above₆ n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨hPV, i1, i1', i2, i2', hne, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨modularCoordinates₂ P, ⟨himg n k p P hPV, i1, i1', i2, i2', hne, h1, h2⟩, hPV, rfl⟩
  · push Not at hi
    rw [hconst n k p hnsg hi]
    exact Set.finite_empty

theorem max_of_lin {σ : Type} (Q : Ideal (MvPolynomial σ ZilberPinkModularCurves.Qb)) (hQ : Q.IsPrime)
    (a : σ → ZilberPinkModularCurves.Qb) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ ZilberPinkModularCurves.Qb, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra hne
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 hne).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem isMaximal_of_isPrime_of_strict_le {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hp : IsModularTorusCurve p)
    (Q : Ideal (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb)) (hQ : Q.IsPrime) (hle : pX p ≤ Q)
    (f : MvPolynomial (Fin n) ZilberPinkModularCurves.Qb) (hfQ : f ∈ Q) (hfp : f ∉ pX p) : Q.IsMaximal := by
  have htrB := trdeg_le_one' p hp.1 hp.2.1.le
  have hpX := pX_isPrime_of_curve p hp
  have htrA : Algebra.trdeg ZilberPinkModularCurves.Qb (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := ZilberPinkModularCurves.Qb) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) htrB
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : ZilberPinkModularCurves.Qb, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := exists_constant_term_relation_of_trdeg_le_one (pX p) hpX htrA i f hfp
    have hwQ : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ZilberPinkModularCurves.Qb) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap ZilberPinkModularCurves.Qb (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb))
          (MvPolynomial.X i)) f) hfQ
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at hwQ
    rcases hQ.mem_or_mem hwQ with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, hqQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using hqQ
  choose a ha using hx
  exact max_of_lin Q hQ a ha

theorem eq_one_of {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at h1'
      exact ENat.top_ne_one h1'.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem contractionPrimeKrullDimOne_holds : ZilberPinkModular.MixedModularTorusHeights.ContractionPrimeKrullDimOne := by
  intro n k p hp hex
  obtain ⟨i0, hi0⟩ := hex
  have hi0' : ∀ a : ZilberPinkModularCurves.Qb, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : ModularTorusPolynomialRing n k) ∉ p := hi0
  have hpX := pX_isPrime_of_curve p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p) := Ideal.Quotient.isDomain _
  have hle1 : Ring.KrullDimLE 1 (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (pX p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hfQ : f ∈ Q := hzI
    have hfp : f ∉ pX p := fun h => hz0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hleQ : pX p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have hQm := isMaximal_of_isPrime_of_strict_le p hp Q hQp hleQ f hfQ hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (pX p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact hleQ
    have hmap := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (pX p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p) := by
    intro h0
    have hfield := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p)
    have hmax : (pX p).IsMaximal := Ideal.Quotient.maximal_of_isField _ hfield
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ZilberPinkModularCurves.Qb)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ pX p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact hi0' (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 hle1
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact eq_one_of h1 h0

theorem contractionDimOneImplication_holds : ZilberPinkModular.MixedModularTorusHeights.ContractionDimOneImplication := fun _ => contractionPrimeKrullDimOne_holds

theorem modular_torus_main_holds : ZilberPinkModular.MM :=
  conditionalMM_holds ZilberPinkModularCurves.Top.zilberPinkModularCurves_holds contractionPrimeKrullDimOne_holds contractionNotSpecial_holds ZilberPinkModular.MixedModularTorusHeights.projectionMemZeroLocusContraction_holds
    projectionHasFiniteFibres_holds constantCoordsGiveEmptySet_holds

end

end ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction
