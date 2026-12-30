import Mathlib
import ZilberPink.ModularCurves.GeneralField.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C.TorsionIntegralityAndRelations

open Polynomial

noncomputable section

variable {r : ℕ}

theorem exists_denom (t : Fin r → ℂ) (S : Finset (RationalAdjoinTuple t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : RationalAdjoinTuple t, ∃ pq : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t pq.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t pq.2 = MvPolynomial.aeval t pq.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, hv, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu hv
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 hv
    by_cases hq0 : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, hq0]⟩
    · exact ⟨(p, q), hq0, by rw [huv]; exact div_mul_cancel₀ _ hq0⟩
  choose pq hpq using key
  refine ⟨∏ c ∈ S, (pq c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (pq c).2 ∣ ∏ c ∈ S, (pq c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(pq c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem exists_point (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra hne
  push Not at hne
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [hne a]
  exact h0 (by simp [h1])

theorem ev_rat (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : Qb)) p = algebraMap ℚ Qb (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance isAlgebraic_ratAlgebraicClosure : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ ℂ

theorem algebraicIndependent_algebraicClosure (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent Qb t :=
  ht.extendScalars Qb

theorem core (t : Fin r → ℂ) (htb : AlgebraicIndependent Qb t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (ht0 : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (RationalAdjoinTuple t)[X]) (hmon : ∀ j, (f j).Monic)
    (hroot : ∀ j, aeval (z j) (f j) = 0)
    (hcoef : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → Qb, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) Qb, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) Qb := MvPolynomial.map (algebraMap ℚ Qb) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) Qb) := Submonoid.powers h
  let L := Localization M
  let gT : MvPolynomial (Fin r) Qb →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) Qb →ₐ[Qb] ℂ).toRingHom
  let gA : MvPolynomial (Fin r) Qb →+* Qb :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : Qb)) : MvPolynomial (Fin r) Qb →ₐ[Qb] Qb).toRingHom
  have hgTh : gT h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap Qb t hq
  have hgTp : ∀ p : MvPolynomial (Fin r) ℚ,
      gT (MvPolynomial.map (algebraMap ℚ Qb) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap Qb t p
  have hgAp : ∀ p : MvPolynomial (Fin r) ℚ,
      gA (MvPolynomial.map (algebraMap ℚ Qb) p) = algebraMap ℚ Qb (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ Qb) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, ev_rat]
  have hgA0 : gA h ≠ 0 := by
    rw [h_def, hgAp]
    exact (_root_.map_ne_zero _).2 ha0
  have hgT_inj : Function.Injective gT := htb
  have huT : ∀ y : M, IsUnit (gT y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (hgTh ▸ ht0)).pow k
  have huA : ∀ y : M, IsUnit (gA y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 hgA0).pow k
  let ι : L →+* ℂ := IsLocalization.lift huT
  let φ : L →+* Qb := IsLocalization.lift huA
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) Qb) L p) = gT p := IsLocalization.lift_eq huT
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) Qb) L p) = gA p := IsLocalization.lift_eq huA
  have hι_inj : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff huT).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [hgT_inj e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (RationalAdjoinTuple t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) Qb) L h = algebraMap (MvPolynomial (Fin r) Qb) L (MvPolynomial.map (algebraMap ℚ Qb) p) := by
    intro j
    have hl : (f j).map (algebraMap (RationalAdjoinTuple t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := hcoef j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ Qb) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ Qb) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, hgTp, hgTh] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ ht0 e1
    obtain ⟨q, hqm, hqd, hqmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((hmon j).map _)
    refine ⟨q, hqmon, by rw [hqd, (hmon j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := hcoef j k
    refine ⟨p, hι_inj ?_⟩
    simp only [map_mul, hι, hgTp, hgTh]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs hqmon hqdeg hqmap hqcoef using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, hqmon j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, hqmap j, eval_map, ← aeval_def]
    exact hroot j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have hLA_inj : Function.Injective (algebraMap L A) := fun l l' e =>
    hι_inj (congrArg Subtype.val e)
  have hφs : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) Qb) L (MvPolynomial.C q), by
    rw [hφ]; simp [gA]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφs
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hLA_inj]; exact bot_le)
  haveI := hQmax
  let cQ : Qb →+* L := (algebraMap (MvPolynomial (Fin r) Qb) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (cQ q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) Qb) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [gA]
  let ψ : Qb →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp cQ)
  have hmkL : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (cQ (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra Qb (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral Qb (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, hpv⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap Qb (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (hmkL l).symm
    rw [eval₂_map, hc, ← hom_eval₂, hpv, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qb)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* Qb := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, hmkL])
  let zh : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (zh j), fun j => ?_, fun P hP => ?_⟩
  ·
    have hz0 : aeval (zh j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (zh j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, hqmap j, eval_map, ← aeval_def]
      exact hroot j
    have hz1 : ((qs j).map φ).eval (s (zh j)) = 0 := by
      have e3 := congrArg s hz0
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at e3
      rw [eval_map]
      exact e3
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ Qb) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := hqcoef j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, hgAp] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, hgmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((hqmon j).map φ)
    refine ⟨g, hgmon, by rw [hgd, (hqmon j).natDegree_map, hqdeg j], ?_⟩
    rw [show ((s (zh j) : Qb) : ℂ) = algebraMap Qb ℂ (s (zh j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, hz1, map_zero]
  ·
    let cA : Qb →+* A := (algebraMap L A).comp cQ
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) Qb) L (MvPolynomial.X i))) zh
    have e0 : MvPolynomial.eval₂ cA v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ cA v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) Qb) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [gT]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) Qb) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [gT]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have hsc : s.comp cA = RingHom.id Qb := RingHom.ext fun q => by
      change s (algebraMap L A (cQ q)) = q
      rw [hsL, hφc]
    rw [hsc] at e1
    have e2 := congrArg (algebraMap Qb ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap Qb ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) Qb) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [gA]
    | inr j => rfl

def inverseRelation (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) Qb :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ Qb)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem aeval_inverseRelation (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (inverseRelation r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [inverseRelation, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end ZilberPinkModularCurves.C.TorsionIntegralityAndRelations

namespace ZilberPinkModularCurves.C

open Polynomial

theorem C4_holds : C4 := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have htb := TorsionIntegralityAndRelations.algebraicIndependent_algebraicClosure t ht
  set w : ℂ := (aeval x b)⁻¹ with hw_def
  have hxi : IsIntegral (RationalAdjoinTuple t) x := hx.isIntegral
  have hβ : IsAlgebraic (RationalAdjoinTuple t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (RationalAdjoinTuple t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (RationalAdjoinTuple t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (RationalAdjoinTuple t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (RationalAdjoinTuple t)[X] := fun j => minpoly (RationalAdjoinTuple t) (z j)
  obtain ⟨hq, ht0, hS⟩ := TorsionIntegralityAndRelations.exists_denom t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := TorsionIntegralityAndRelations.exists_point t hq ht0
  have hcoef : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', hdeg, hP⟩ := TorsionIntegralityAndRelations.core t htb hq a ht0 ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) hcoef
  have hdeg' : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, hgmon, hgd, hg0⟩ := hdeg j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ hgmon hg0)
  refine ⟨a, z' 0, z' 1, ?_, (hdeg' 0).trans hdx, (hdeg' 1).trans hdy, fun P hP0 => ?_⟩
  · intro hb0
    have e := hP (TorsionIntegralityAndRelations.inverseRelation r b) (by
      rw [TorsionIntegralityAndRelations.aeval_inverseRelation]
      simp [z, w, hb])
    rw [TorsionIntegralityAndRelations.aeval_inverseRelation] at e
    simp [hb0] at e
  · have hv : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, hv]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem algebraicDegreeSpecialisation_holds : AlgebraicDegreeSpecialisation := algebraicDegreeSpecialisation_of_specialisation C4_holds

end ZilberPinkModularCurves.C
