/- Reading edition
Lifts derivations along injective ring maps, compares valuations of nested valuation
rings, and keeps normal crossings under unit multiplication to reduce the affine normal
crossing frame statement.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry NumberField Module IsLocalRing ArithmeticCore.V.SchemeSetting2 Variety2

namespace AffineNormalCrossingReduction

private theorem exists_lift_derivation {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem map_iterDeriv {S S' A K ι : Type} [CommRing S] [CommRing S'] [CommRing A]
    [CommRing K] [Algebra S A] [Algebra S' K] (ρ : A →+* K) (δ' : ι → Derivation S A A)
    (δ : ι → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (L : List ι) (h : A) :
    ρ (iterDeriv δ' L h) = iterDeriv δ L (ρ h) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [iterDeriv, List.foldr_cons] at ih ⊢
    rw [hδ, ih]

private theorem map_jacobianDet {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (jacobianDet4 δ' u) = jacobianDet4 δ fun i => ρ (u i) := by
  unfold jacobianDet4
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem one_le_valuation_of_le {K : Type} [Field K] {O' O : ValuationSubring K}
    (hle : O' ≤ O) {f : K} (hf : 1 ≤ O'.valuation f) : 1 ≤ O.valuation f := by
  by_contra hlt
  push Not at hlt
  have hf' : f ∈ O'.nonunits :=
    ValuationSubring.nonunits_le_nonunits.2 hle ((ValuationSubring.mem_nonunits_iff _).2 hlt)
  exact not_le.2 ((ValuationSubring.mem_nonunits_iff _).1 hf') hf

private theorem algebraMap_mem_of_rat_mem {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, hpc⟩ := (Algebra.IsIntegral.isIntegral c : IsIntegral ℚ c)
  let φ : ℚ →+* O := (Rat.castHom K).codRestrict O fun q => hO q
  have hint : IsIntegral O (algebraMap k K c) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap O K).comp φ = (algebraMap k K).comp (algebraMap ℚ k) :=
      Subsingleton.elim _ _
    rw [h1, ← Polynomial.hom_eval₂, hpc, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
  rw [← hy]
  exact y.2

private theorem isNormalCrossing_unit_mul {A : Type} [CommRing A] [IsLocalRing A] {e h : A}
    (he : IsUnit e) (hh : IsNormalCrossing h) : IsNormalCrossing (e * h) := by
  obtain ⟨R, _, _, _, _, hfl, hLocal, hm, r, z, hz, ha⟩ := hh
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, hfl, hLocal, hm, r, z, hz,
    ?_⟩
  rw [map_mul, map_mul]
  exact (associated_unit_mul_left _ _ ((he.map _).map _)).trans ha

end AffineNormalCrossingReduction

open AffineNormalCrossingReduction

theorem affine_normal_crossing_reduction : AffineNormalCrossingReduction := by
  unfold AffineNormalCrossingReduction AffineNormalCrossingFrame
  intro hLocal2 hValuationCenter hLocalDiffBasis hCoreAux hLinearSolution hExistsSigma k _ _ V U s t squareCoords D ω κ h O hU ht hT5 hκ hD hh hO
  have hConstMem : ∀ c : k, algebraMap k V.K c ∈ O := algebraMap_mem_of_rat_mem O hO.1
  have hIntegralMem : ∀ f, (∀ x ∈ U.1, IsRegularAt2 x f) → f ∈ O := by
    intro f hf
    have hf' := (ht f).1 hf
    clear hf
    induction hf' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hO.2 j
    | algebraMap r => exact hConstMem r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨x, hxU, hxClosure, O', hOPrime, hdom⟩ := hValuationCenter k V U O hU hIntegralMem
  obtain ⟨I, hli, hISpan⟩ := hLocalDiffBasis k V U s t x ht hxU
  obtain ⟨p, hpMem, hpBasis⟩ := hCoreAux k V x hxClosure
  obtain ⟨hx0, hdLocalEq, hDThird⟩ := hD x hxClosure
  set ρ := algebraMap (V.X.presheaf.stalk x) V.K with hRhoDef
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x) V.K
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq (hLinearSolution k V)
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat (hLinearSolution k V)
  have hSpanTop : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (t (I l))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli hSpanTop.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (t (I l)) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  have hdt : ∀ i l, d l (t (I i)) = if i = l then 1 else 0 := by
    intro i l
    rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  have hdc : ∀ (c : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
      ∑ l, c l • KaehlerDifferential.D k V.K (t (I l)) → ∀ l, d l f = c l := by
    intro c f hf l
    rw [hd, hf]
    simp [← hb, Finsupp.single_apply]
  have hreg : ∀ l (a : V.X.presheaf.stalk x), ∃ a', ρ a' = d l (ρ a) := by
    intro l a
    obtain ⟨c, hc, hca⟩ := hISpan (ρ a) ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (hc l : ∃ a', ρ a' = c l)
    exact ⟨a', by rw [ha', hdc c _ hca l]⟩
  choose d' hd' using fun l => exists_lift_derivation ρ hρ (d l) (hreg l)
  have hPreimage : ∀ j, ∃ a, ρ a = t j := fun j => (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun i => hPreimage (I i)
  have hDual : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt]
    split_ifs <;> simp
  have hunit : IsUnit (jacobianDet4 d' p) := by
    choose e he hed using fun i => hpBasis (t (I i)) (hPreimage (I i))
    choose e' hRewrite31 using fun i l => (he i l : ∃ a, ρ a = e i l)
    have hInverse : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt i j]
      simp only [hd]
      rw [hed i]
      simp
    have hDetUnit : ρ ((Matrix.of e').det * jacobianDet4 d' p) = 1 := by
      unfold jacobianDet4
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← hRewrite31] at hInverse
      exact hInverse i j
    have h1 := hρ (hDetUnit.trans (map_one ρ).symm)
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨hQuotNeZero, ⟨e, he⟩, ⟨e', hRewrite31⟩⟩ := hh x hxU
  obtain ⟨hhNeZero, hDenNe3⟩ := div_ne_zero_iff.1 hQuotNeZero
  have hUnitE : IsUnit e := by
    refine IsUnit.of_mul_eq_one e' (hρ ?_)
    rw [map_mul, he, hRewrite31, mul_inv_cancel₀ hQuotNeZero, map_one]
  have hRhoEq : ρ (e * hx0) = h := by
    rw [map_mul, he, hdLocalEq, div_mul_cancel₀ _ hDenNe3]
  obtain ⟨u, hu, huSpec, huBound⟩ := hLocal2 (V.X.presheaf.stalk x) V.K ρ O' V.dim d' y p (e * hx0)
    hdom hDual hpMem hunit (by rw [hRhoEq]; exact hhNeZero) (isNormalCrossing_unit_mul hUnitE hDThird)
  have hRhoJacobianDet : ρ (jacobianDet4 d' u) = jacobianDet4 d fun i => ρ (u i) := map_jacobianDet ρ d' d hd' u
  refine ⟨I, d, fun i => ρ (u i), hdt, ?_, ?_, ?_⟩
  ·
    obtain ⟨_, -, hKappaX2⟩ := hκ x hxU
    have hScaled : IsRegularFormAt2 x (κ⁻¹ • ω) :=
      (hT5.2 x κ⁻¹).2 (by rw [inv_mul_eq_div, ← inv_div]; exact hKappaX2)
    obtain ⟨T, c, z, hc, hz, hzSpec⟩ := hScaled
    choose c' hc' using fun a => (hc a : ∃ a', ρ a' = c a)
    choose z' hz' using fun a i => (hz a i : ∃ a', ρ a' = z a i)
    have hgen : ∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (ρ a) =
          ∑ i, ρ (c i) • KaehlerDifferential.D k V.K (ρ (y i)) := by
      intro a
      obtain ⟨c, hc, hca⟩ := hISpan (ρ a) ⟨a, rfl⟩
      choose c' hc' using fun l => (hc l : ∃ a', ρ a' = c l)
      simp only [← hc'] at hca
      exact ⟨c', by simp only [hy]; exact hca⟩
    obtain ⟨s0, hs0⟩ := hExistsSigma k V.K (V.X.presheaf.stalk x) V.dim y hgen T c' z'
    refine ⟨ρ s0, hOPrime (hdom.1 s0), ?_⟩
    rw [← hRhoDef] at hs0
    simp only [hy] at hs0
    rw [hzSpec]
    have hzEq : ∀ a, z a = fun i => ρ (z' a i) := fun a => funext fun i => (hz' a i).symm
    simp only [← hc', hzEq, wedge2, Function.comp_apply]
    exact hs0
  · intro i
    rcases hu i with ⟨l, hl⟩ | ⟨L, hL, hl⟩
    · exact Or.inl ⟨I l, by change ρ (u i) = _; rw [hl, hy]⟩
    · exact Or.inr ⟨L, hL, by change ρ (u i) = _; rw [hl, map_iterDeriv ρ d' d hd', hRhoEq]⟩
  · apply one_le_valuation_of_le hOPrime
    rw [hRhoJacobianDet] at huSpec huBound
    rw [hRhoEq] at huBound
    have hu0 : ∀ i, ρ (u i) ≠ 0 := by
      intro i h0
      apply huSpec
      unfold jacobianDet4
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hP : ∏ i, O'.valuation (ρ (u i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hu0 i
    rw [map_div₀, map_mul, map_prod]
    calc (1 : O'.ValueGroup) = (∏ i, O'.valuation (ρ (u i))) * (∏ i, O'.valuation (ρ (u i)))⁻¹ :=
          (mul_inv_cancel₀ hP).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
end ArithmeticCore.Complete2
