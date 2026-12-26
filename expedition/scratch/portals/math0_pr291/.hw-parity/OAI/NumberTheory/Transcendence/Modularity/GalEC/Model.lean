/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.RedPair

/-!
# Economical integral models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
/-- An integral model is economical if any variable change to another
integral model has inverse scaling factor integral. -/
def Economical (M : WeierstrassCurve R) : Prop :=
  ∀ (v : VariableChange K) (N : WeierstrassCurve R),
    v • M.map (algebraMap R K) = N.map (algebraMap R K) →
      ∃ b : R, algebraMap R K b = (v.u⁻¹ : Kˣ)

structure IsModel (E : WeierstrassCurve K) (M : WeierstrassCurve R) : Prop where
  iso : ∃ v : VariableChange K, v • E = M.map (algebraMap R K)
  eco : Economical K M

variable {M N : WeierstrassCurve R} {E : WeierstrassCurve K}

lemma IsModel.redPair_eq [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
    (h : IsModel E M) (h' : IsModel E N) {k : Type} [Field k] (i : R →+* k) :
    redPair (M.map i) = redPair (N.map i) := by
  obtain ⟨v,e⟩ := h.iso
  obtain ⟨v',e'⟩ := h'.iso
  let c := v' * v⁻¹
  have hc : c • M.map (algebraMap R K) = N.map (algebraMap R K) := by
    unfold c
    rw [mul_smul, ← e, inv_smul_smul, e']
  obtain ⟨b,hb⟩ := h.eco c N hc
  obtain ⟨a,ha⟩ := h'.eco c⁻¹ M (by rw [← hc, inv_smul_smul])
  have ha' : algebraMap R K a = c.u := by rw [ha]; rfl
  have he : a*b = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, ha', hb]
    exact c.u.mul_inv
  let u : Rˣ := ⟨a,b,he,(mul_comm _ _).trans he⟩
  have : (M.map (algebraMap R K)).IsIntegral R := ⟨⟨M,rfl⟩⟩
  have : (N.map (algebraMap R K)).IsIntegral R := ⟨⟨N,rfl⟩⟩
  obtain ⟨w,hw⟩ := variableChange_integral_of_u_integral hc (u := u) ha'
  have hMN : w • M = N := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    beta_reduce
    rw [← map_variableChange, show w.map (algebraMap R K) = c from hw, hc]
  rw [← hMN, ← map_variableChange, redPair_change]

section Transport
variable {S L : Type} [CommRing S] [Field L] [Algebra S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K))
include e

lemma model_sq (M : WeierstrassCurve R) :
    (M.map i.toRingHom).map (algebraMap S L) =
      (M.map (algebraMap R K)).map j.toRingHom :=
  congrArg M.map e

lemma IsModel.transport (h : IsModel E M) :
    IsModel (E.map j.toRingHom) (M.map i.toRingHom) where
  iso := by
    obtain ⟨v,hv⟩ := h.iso
    refine ⟨v.map j.toRingHom, ?_⟩
    rw [map_variableChange, hv, model_sq i j e]
  eco := by
    intro w N he
    obtain ⟨v,rfl⟩ : ∃ v : VariableChange K, v.map j.toRingHom = w :=
      ⟨w.map j.symm.toRingHom, by
        rw [VariableChange.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, VariableChange.map_id]⟩
    obtain ⟨N,rfl⟩ : ∃ N' : WeierstrassCurve R, N'.map i.toRingHom = N :=
      ⟨N.map i.symm.toRingHom, by
        rw [map_map, RingEquiv.toRingHom_comp_symm_toRingHom, WeierstrassCurve.map_id]⟩
    rw [model_sq i j e, model_sq i j e, map_variableChange] at he
    obtain ⟨b,hb⟩ := h.eco v N (WeierstrassCurve.map_injective j.toRingHom.injective he)
    exact ⟨i b, (RingHom.congr_fun e b).trans (congrArg j hb)⟩

end Transport

section DVR
open IsDiscreteValuationRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (R) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

lemma economical_integralModel (E : WeierstrassCurve K) [E.IsMinimal R] [E.IsElliptic] :
    Economical K (E.integralModel R) := by
  intro v N e
  rw [show (E.integralModel R).map (algebraMap R K) = E from baseChange_integralModel_eq ..] at e
  have : (v • E).IsIntegral R := ⟨⟨N,e⟩⟩
  have h := (IsMinimal.val_Δ_maximal (R := R) (W := E)).le (j := v) this
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral,
    valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow] at h
  refine mem_integers_of_valuation_le_one K _ fun w => ?_
  rw [show w = maximalIdeal R from HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)]
  rw [← pow_le_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0),
    ← mul_le_mul_iff_left₀ (((maximalIdeal R).valuation K).pos_iff.mpr E.isUnit_Δ.ne_zero), one_mul]
  exact h

/-- An integral equation with unit discriminant is already economical. -/
lemma economical_good (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve R) [M.IsElliptic] : Economical K M := by
  intro v N h
  refine mem_integers_of_valuation_le_one K _ fun w => ?_
  have he : valuation K w (M.map (algebraMap R K)).Δ = 1 := by
    rw [map_Δ, valuation_eq_one_iff_notMem]
    exact fun hm => w.isPrime.ne_top (w.asIdeal.eq_top_of_isUnit_mem hm M.isUnit_Δ)
  have hn : valuation K w (v • M.map (algebraMap R K)).Δ ≤ 1 := by
    rw [h, map_Δ]
    exact valuation_le_one w _
  rwa [variableChange_Δ, map_mul, map_pow, he, mul_one,
    pow_le_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)] at hn

variable (E)

def model : WeierstrassCurve R :=
  (E.minimal R).integralModel R

lemma isModel [E.IsElliptic] : IsModel E (model R E) := by
  have : (E.minimal R).IsElliptic := by unfold minimal; infer_instance
  exact ⟨⟨(E.exists_isMinimal R).choose, (baseChange_integralModel_eq R (E.minimal R)).symm⟩, economical_integralModel R _⟩

open IsLocalRing

/-- Local parameter pair. -/
def localPair : ℤ × ℤ :=
  redPair ((model R E).map (residue R))

variable {E R}

lemma IsModel.localPair_eq [E.IsElliptic] (h : IsModel E M) :
    localPair R E = redPair (M.map (residue R)) := by
  exact (isModel R E).redPair_eq h _

lemma localPair_transport (E : WeierstrassCurve K) [E.IsElliptic]
    {S L : Type} [CommRing S] [Field L] [Algebra S L]
    [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K)) :
    localPair S (E.map j.toRingHom) = localPair R E := by
  rw [((isModel R E).transport i j e).localPair_eq, (isModel R E).localPair_eq,
    ← redPair_equiv ((model R E).map (residue R)) (ResidueField.mapEquiv i), map_map, map_map]
  rw [show (ResidueField.mapEquiv i).toRingHom.comp (residue R) =
    (residue S).comp i.toRingHom from RingHom.ext (ResidueField.map_residue _)]

variable (R E)
variable (F : WeierstrassCurve K) [F.IsMinimal R]

lemma redPair_good (hg : F.HasGoodReduction R) :
    redPair (F.reduction R) =
      ((Nat.card (ResidueField R) : ℤ) + 1 - Nat.card (F.reduction R).toAffine.Point,
        (Nat.card (ResidueField R) : ℤ)) := by
  have := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
  rw [redPair, ite_eq_left (F.reduction R).isUnit_Δ.ne_zero]

lemma redPair_bad_aux (h : ¬F.HasGoodReduction R) :
    ¬(F.reduction R).Δ ≠ 0 :=
  fun hn => h ((hasGoodReduction_iff_isElliptic_reduction R).mpr
    ⟨isUnit_iff_ne_zero.mpr hn⟩)

lemma c₄_reduction_eq_zero :
    (F.reduction R).c₄ = 0 ↔
      (valuation K (IsDiscreteValuationRing.maximalIdeal R)) F.c₄ < 1 := by
  rw [reduction, map_c₄, residue_eq_zero_iff, ← integralModel_c₄_eq R F,
    valuation_lt_one_iff_mem]
  rfl

open Classical in
lemma redPair_mul (hm : F.HasMultiplicativeReduction R) :
    redPair (F.reduction R) =
      ((if F.HasSplitMultiplicativeReduction R then 1 else -1),0) := by
  have hc : (F.reduction R).c₄ ≠ 0 := (c₄_reduction_eq_zero R F).not.mpr
    (by rw [hm.multiplicativeReduction]; exact lt_irrefl _)
  rw [redPair, ite_eq_right (redPair_bad_aux R F hm.not_hasGoodReduction), ite_eq_left hc]
  have hs : (tangentPoly (F.reduction R)).Splits ↔ F.HasSplitMultiplicativeReduction R := by
    rw [reduction, tangentPoly_map, hasSplitMultiplicativeReduction_iff]
    exact ⟨fun h => ⟨hm,h⟩, fun ⟨_,h⟩ => h⟩
  simp only [hs]

lemma redPair_additive (ha : F.HasAdditiveReduction R) :
    redPair (F.reduction R) = (0,0) := by
  rw [redPair, ite_eq_right (redPair_bad_aux R F ha.not_hasGoodReduction),
    ite_eq_right (not_not.mpr ((c₄_reduction_eq_zero R F).mpr ha.additiveReduction))]

open Polynomial in
lemma localPolynomial_eq :
    E.localPolynomial R =
      1 - C (localPair R E).1 * X + C (localPair R E).2 * X ^ 2 := by
  classical
  have : localPair R E = redPair ((E.minimal R).reduction R) := rfl
  rw [this, localPolynomial]
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R
    (W := E.minimal R) with h|h|h
  · rw [ite_eq_left h, redPair_good R _ h]
  · rw [ite_eq_right h.not_hasGoodReduction, ite_eq_left h, redPair_mul R _ h]
    split <;> simp
  · have hn : ¬ (E.minimal R).HasSplitMultiplicativeReduction R :=
      fun hs => h.not_hasMultiplicativeReduction R hs.toHasMultiplicativeReduction
    rw [ite_eq_right h.not_hasGoodReduction, ite_eq_right hn, ite_eq_right h.not_hasMultiplicativeReduction,
      redPair_additive R _ h]
    simp

end DVR

end OAI.NumberTheory.Transcendence.Modularity.EC
