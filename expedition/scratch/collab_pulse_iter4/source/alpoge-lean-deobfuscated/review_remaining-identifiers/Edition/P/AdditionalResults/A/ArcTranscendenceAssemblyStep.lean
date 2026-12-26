/- Reading edition
Embeds real-analytic arcs on (0,1) into their fraction field, transfers polynomial and
modular relations through ultrafilter germs, and combines these with Ramanujan identities
to give the transcendence-degree induction step.
-/

import Mathlib
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.A.AlgebraicMatroidTranscendenceDegree
import P.AdditionalResults.M.ModularRelationOverAlgebraicNumbers
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.ArcTranscendenceStep

open ModularUnlikelyIntersections (IsModularRelated IsCM2)

noncomputable section


theorem fixed_data_transfer (h2f : UltrafilterFiniteRangeConst) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, hmSpec⟩ := hm
  rw [dif_pos hm1] at hmSpec
  exact hmSpec ▸ hm1.choose_spec

theorem eventually_exists_choice {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev FrobeniusNorm : Type := FractionRing EntrywiseAnalyticAt

open Classical in
def toM (f : OpenUnitInterval → ℂ) : FrobeniusNorm := if h : f ∈ EntrywiseAnalyticAt then algebraMap EntrywiseAnalyticAt FrobeniusNorm ⟨f, h⟩ else 0

theorem toM_of_mem {f : OpenUnitInterval → ℂ} (h : f ∈ EntrywiseAnalyticAt) : toM f = algebraMap EntrywiseAnalyticAt FrobeniusNorm ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem toM_inj {f g : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) (hg : g ∈ EntrywiseAnalyticAt) : toM f = toM g ↔ f = g := by
  rw [toM_of_mem hf, toM_of_mem hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective EntrywiseAnalyticAt FrobeniusNorm h)
  · intro h
    subst h
    rfl

theorem toM_eq_zero_iff {f : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) : toM f = 0 ↔ f = 0 := by
  rw [toM_of_mem hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective EntrywiseAnalyticAt FrobeniusNorm (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap EntrywiseAnalyticAt FrobeniusNorm)

theorem const_mem2 (c : ℂ) : (fun _ : OpenUnitInterval => c) ∈ EntrywiseAnalyticAt := EntrywiseAnalyticAt.algebraMap_mem c

theorem toM_const (c : ℂ) : toM (fun _ => c) = algebraMap ℂ FrobeniusNorm c := by
  rw [toM_of_mem (const_mem2 c), IsScalarTower.algebraMap_apply ℂ EntrywiseAnalyticAt FrobeniusNorm]
  rfl

theorem toM_mul {f g : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) (hg : g ∈ EntrywiseAnalyticAt) : toM (f * g) = toM f * toM g := by
  rw [toM_of_mem hf, toM_of_mem hg, toM_of_mem (EntrywiseAnalyticAt.mul_mem hf hg), ← map_mul]
  rfl

theorem toM_add {f g : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) (hg : g ∈ EntrywiseAnalyticAt) : toM (f + g) = toM f + toM g := by
  rw [toM_of_mem hf, toM_of_mem hg, toM_of_mem (EntrywiseAnalyticAt.add_mem hf hg), ← map_add]
  rfl

theorem toM_sub {f g : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) (hg : g ∈ EntrywiseAnalyticAt) : toM (f - g) = toM f - toM g := by
  rw [toM_of_mem hf, toM_of_mem hg, toM_of_mem (EntrywiseAnalyticAt.sub_mem hf hg), ← map_sub]
  rfl

theorem toM_pow {f : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [toM_of_mem hf, toM_of_mem (EntrywiseAnalyticAt.pow_mem hf k), ← map_pow]
  rfl

theorem eval_mem_and_toM_eval {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → OpenUnitInterval → ℂ) (hf : ∀ j, f j ∈ EntrywiseAnalyticAt) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ EntrywiseAnalyticAt ∧
      MvPolynomial.eval₂ (algebraMap ℂ FrobeniusNorm) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨const_mem2 a, (toM_const a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, toM_add hp.1 hq.1]
    exact ⟨EntrywiseAnalyticAt.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, toM_mul hp.1 (hf j)]
    exact ⟨EntrywiseAnalyticAt.mul_mem hp.1 (hf j), rfl⟩

theorem eval_germ {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* ModularFiniteness.Z.Germs β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : ModularFiniteness.Z.Germs β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : ModularFiniteness.Z.Germs β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : ModularFiniteness.Z.Germs β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem germ_eq_zero_iff2 {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : ModularFiniteness.Z.Germs β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def bivariateToMv {hK6 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ hK6) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) : MvPolynomial (Fin n) hK6 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem aeval_bivariatePack_eq_evalEval {hK6 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ hK6) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial ModularUnlikelyIntersections.AlgNumbers)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (bivariateToMv hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (ModularUnlikelyIntersections.C.mapBivariate ModularUnlikelyIntersections.AlgNumbers)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [ModularUnlikelyIntersections.C.mapBivariate]
        · simp [ModularUnlikelyIntersections.C.mapBivariate]
      exact RingHom.congr_fun h2 q
    · simp [ModularUnlikelyIntersections.C.mapBivariate]
  have := RingHom.congr_fun key Ψ
  simpa [bivariateToMv, Polynomial.coe_evalEvalRingHom] using this

theorem isModularRelated_of_vanishing_ideal (hPointInput2 : ModularUnlikelyIntersections.C.FieldEmbeddingTransfer) {hK6 : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ hK6) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) hK6, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, IsModularRelated N (p s i) (p s k)) : IsModularRelated N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (ModularUnlikelyIntersections.not_isModularRelated_zero _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := hPointInput2 N hN1
  rw [hΨ]
  intro j
  have := h (bivariateToMv hQb i k (Ψ j)) (fun s => by rw [aeval_bivariatePack_eq_evalEval]; exact (hΨ _ _).1 (hN s) j)
  rwa [aeval_bivariatePack_eq_evalEval] at this

theorem jFunction_eq2 {z : ℂ} (h : 0 < z.im) : ModularFiniteness.jComplex z = ModularUnlikelyIntersections.jComplex z := by
  rw [ModularFiniteness.jComplex, dif_pos h, ← ModularUnlikelyIntersections.jComplex_coe ⟨z, h⟩]

theorem openUnitInterval_not_countable : ¬ (Set.univ : Set OpenUnitInterval).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem exists_mobius_of_related_j_arcs (hBase43 : countableZeros) (hIndexJ : ModularUnlikelyIntersections.J.MobiusOfIsogenyRelated) {f g : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) (hg : g ∈ EntrywiseAnalyticAt)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, IsModularRelated N (ModularFiniteness.jComplex (f s)) (ModularFiniteness.jComplex (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ModularUnlikelyIntersections.IsPosDetMobiusImage M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := hIndexJ N (f s) (g s) (hfi s) (hgi s)
      (by rw [← jFunction_eq2 (hfi s), ← jFunction_eq2 (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have hExistsUncountable : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply openUnitInterval_not_countable
    have e : (Set.univ : Set OpenUnitInterval) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := hExistsUncountable
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : OpenUnitInterval → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ EntrywiseAnalyticAt :=
      EntrywiseAnalyticAt.sub_mem (EntrywiseAnalyticAt.add_mem (EntrywiseAnalyticAt.mul_mem (const_mem2 _) hf) (const_mem2 _))
        (EntrywiseAnalyticAt.mul_mem hg (EntrywiseAnalyticAt.add_mem (EntrywiseAnalyticAt.mul_mem (const_mem2 _) hf) (const_mem2 _)))
    have hz : h = 0 := by
      by_contra hNonzero
      refine hM (Set.Countable.mono (fun s hs => ?_) (hBase43 h hmem hNonzero))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem j_comp_mem_analytic (h4 : eisensteinAnalyticity) {f : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => ModularFiniteness.jComplex (f s)) ∈ EntrywiseAnalyticAt := by
  obtain ⟨-, -, hQ, hR, hEisen, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ restrictedAnalyticSet := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ restrictedAnalyticSet := hR
  obtain ⟨qFun, hQBound, hQe⟩ := hQ'
  obtain ⟨rFun, hFBound, hBezout⟩ := hR'
  have hNonzero : ∀ s : OpenUnitInterval, qFun s ^ 3 - rFun s ^ 2 ≠ 0 := fun s => by
    have hp := hEisen s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = qFun s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = rFun s := hBezout s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ restrictedAnalyticSet
  refine ⟨fun t => 1728 * qFun t ^ 3 / (qFun t ^ 3 - rFun t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => qFun t ^ 3) t := (hQBound t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => rFun t ^ 2) t := (hFBound t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (hNonzero ⟨t, ht⟩)
  · have hp := hEisen s
    simp only [ModularFiniteness.jInvariantFromQR] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = qFun s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = rFun s := hBezout s
    show ModularFiniteness.jComplex (f s) = 1728 * qFun s ^ 3 / (qFun s ^ 3 - rFun s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem trdeg_le_encard_of_mem_adjoin {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : ModularFiniteness.growthRate C A ≤ B.encard := by
  have h1 := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_union_algebraic_holds C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold ModularFiniteness.growthRate at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem degree_le_encard {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    ModularFiniteness.growthRate C A ≤ A.encard := Matroid.eRk_le_encard _ _


def hTendstoF (f : OpenUnitInterval → ℂ) : OpenUnitInterval → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def hDecomp8 (E : UpperHalfPlane → ℂ) (f : OpenUnitInterval → ℂ) : OpenUnitInterval → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem compUpperOrZero_eq (E : UpperHalfPlane → ℂ) {f : OpenUnitInterval → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    hDecomp8 E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [hDecomp8, dif_pos (hfi s)]

theorem derivation_toM_eq (D_one_pos : Derivation ℂ FrobeniusNorm FrobeniusNorm)
    (hClosed25 : ∀ f : EntrywiseAnalyticAt, ∃ g : EntrywiseAnalyticAt, (g : OpenUnitInterval → ℂ) = intervalDeriv f ∧
      D_one_pos (algebraMap EntrywiseAnalyticAt FrobeniusNorm f) = algebraMap EntrywiseAnalyticAt FrobeniusNorm g) {f : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) :
    intervalDeriv f ∈ EntrywiseAnalyticAt ∧ D_one_pos (toM f) = toM (intervalDeriv f) := by
  obtain ⟨g, hg1, hg2⟩ := hClosed25 ⟨f, hf⟩
  have hm : intervalDeriv f ∈ EntrywiseAnalyticAt := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [toM_of_mem hf, hg2, toM_of_mem hm]
  congr 1
  exact Subtype.ext hg1

theorem ramanujan_relations_toM [IsDomain EntrywiseAnalyticAt] (h4 : eisensteinAnalyticity) (D_one_pos : Derivation ℂ FrobeniusNorm FrobeniusNorm)
    (hClosed25 : ∀ f : EntrywiseAnalyticAt, ∃ g : EntrywiseAnalyticAt, (g : OpenUnitInterval → ℂ) = intervalDeriv f ∧
      D_one_pos (algebraMap EntrywiseAnalyticAt FrobeniusNorm f) = algebraMap EntrywiseAnalyticAt FrobeniusNorm g) {f : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt)
    (hfi : ∀ s, 0 < (f s).im) :
    hTendstoF f ∈ EntrywiseAnalyticAt ∧
    D_one_pos (toM (hDecomp8 EisensteinSeries.E2 f)) = D_one_pos (toM (hTendstoF f)) *
      (toM (hDecomp8 EisensteinSeries.E2 f) ^ 2 - toM (hDecomp8 (⇑ModularForm.E₄) f)) ∧
    D_one_pos (toM (hDecomp8 (⇑ModularForm.E₄) f)) = D_one_pos (toM (hTendstoF f)) *
      (4 * (toM (hDecomp8 EisensteinSeries.E2 f) * toM (hDecomp8 (⇑ModularForm.E₄) f) -
        toM (hDecomp8 (⇑ModularForm.E₆) f))) ∧
    D_one_pos (toM (hDecomp8 (⇑ModularForm.E₆) f)) = D_one_pos (toM (hTendstoF f)) *
      (6 * (toM (hDecomp8 EisensteinSeries.E2 f) * toM (hDecomp8 (⇑ModularForm.E₆) f) -
        toM (hDecomp8 (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (hDecomp8 (⇑ModularForm.E₄) f) ^ 3 - toM (hDecomp8 (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => ModularFiniteness.jComplex (f s)) = 1728 * toM (hDecomp8 (⇑ModularForm.E₄) f) ^ 3 /
      (toM (hDecomp8 (⇑ModularForm.E₄) f) ^ 3 - toM (hDecomp8 (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, hEisen, -⟩ := h4 f hf hfi
  simp only [compUpperOrZero_eq _ hfi]
  have ht' : hTendstoF f ∈ EntrywiseAnalyticAt := ht
  set t0 : OpenUnitInterval → ℂ := hTendstoF f with hPos12
  set P0 : OpenUnitInterval → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set e4Vals : OpenUnitInterval → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with hQNeZero7
  set e6Vals : OpenUnitInterval → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with hCoeffZero33
  have hDerivRel : ∀ s, intervalDeriv P0 s = intervalDeriv t0 s * (P0 s ^ 2 - e4Vals s) ∧
      intervalDeriv e4Vals s = intervalDeriv t0 s * (4 * (P0 s * e4Vals s - e6Vals s)) ∧
      intervalDeriv e6Vals s = intervalDeriv t0 s * (6 * (P0 s * e6Vals s - e4Vals s ^ 2)) ∧ e4Vals s ^ 3 ≠ e6Vals s ^ 2 ∧
      1728 * e4Vals s ^ 3 / (e4Vals s ^ 3 - e6Vals s ^ 2) = ModularFiniteness.jComplex (f s) := fun s => by
    have h := hEisen s
    simp only [ModularFiniteness.jInvariantFromQR] at h
    exact h
  obtain ⟨hdt, hGermNe⟩ := derivation_toM_eq D_one_pos hClosed25 ht'
  obtain ⟨hdP, hPDeriv⟩ := derivation_toM_eq D_one_pos hClosed25 hP
  obtain ⟨hdQ, hQDeriv⟩ := derivation_toM_eq D_one_pos hClosed25 hQ
  obtain ⟨hdR, hRDeriv⟩ := derivation_toM_eq D_one_pos hClosed25 hR
  have hDerivP : intervalDeriv P0 = intervalDeriv t0 * (P0 ^ 2 - e4Vals) := funext fun s => (hDerivRel s).1
  have hDerivQ : intervalDeriv e4Vals = intervalDeriv t0 * ((fun _ => (4 : ℂ)) * (P0 * e4Vals - e6Vals)) :=
    funext fun s => (hDerivRel s).2.1
  have hDerivR : intervalDeriv e6Vals = intervalDeriv t0 * ((fun _ => (6 : ℂ)) * (P0 * e6Vals - e4Vals ^ 2)) :=
    funext fun s => (hDerivRel s).2.2.1
  have hNonzero : e4Vals ^ 3 - e6Vals ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (hDerivRel _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := j_comp_mem_analytic h4 hf hfi
  have hQR : e4Vals ^ 3 - e6Vals ^ 2 ∈ EntrywiseAnalyticAt := EntrywiseAnalyticAt.sub_mem (EntrywiseAnalyticAt.pow_mem hQ 3) (EntrywiseAnalyticAt.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPDeriv, hDerivP, toM_mul hdt (EntrywiseAnalyticAt.sub_mem (EntrywiseAnalyticAt.pow_mem hP 2) hQ), toM_sub (EntrywiseAnalyticAt.pow_mem hP 2) hQ,
      toM_pow hP, hGermNe]
  · rw [hQDeriv, hDerivQ, toM_mul hdt (EntrywiseAnalyticAt.mul_mem (const_mem2 4) (EntrywiseAnalyticAt.sub_mem (EntrywiseAnalyticAt.mul_mem hP hQ) hR)),
      toM_mul (const_mem2 4) (EntrywiseAnalyticAt.sub_mem (EntrywiseAnalyticAt.mul_mem hP hQ) hR), toM_const,
      toM_sub (EntrywiseAnalyticAt.mul_mem hP hQ) hR, toM_mul hP hQ, hGermNe, map_ofNat]
  · rw [hRDeriv, hDerivR, toM_mul hdt (EntrywiseAnalyticAt.mul_mem (const_mem2 6) (EntrywiseAnalyticAt.sub_mem (EntrywiseAnalyticAt.mul_mem hP hR)
      (EntrywiseAnalyticAt.pow_mem hQ 2))), toM_mul (const_mem2 6) (EntrywiseAnalyticAt.sub_mem (EntrywiseAnalyticAt.mul_mem hP hR) (EntrywiseAnalyticAt.pow_mem hQ 2)),
      toM_const, toM_sub (EntrywiseAnalyticAt.mul_mem hP hR) (EntrywiseAnalyticAt.pow_mem hQ 2), toM_mul hP hR, toM_pow hQ, hGermNe,
      map_ofNat]
  · rw [← toM_pow hQ, ← toM_pow hR, ← toM_sub (EntrywiseAnalyticAt.pow_mem hQ 3) (EntrywiseAnalyticAt.pow_mem hR 2)]
    intro h
    exact hNonzero ((toM_eq_zero_iff hQR).1 h)
  · have hne' : toM (e4Vals ^ 3 - e6Vals ^ 2) ≠ 0 := fun h => hNonzero ((toM_eq_zero_iff hQR).1 h)
    rw [← toM_pow hQ, ← toM_pow hR, ← toM_sub (EntrywiseAnalyticAt.pow_mem hQ 3) (EntrywiseAnalyticAt.pow_mem hR 2), eq_div_iff hne',
      ← toM_mul hj hQR, show (1728 : FrobeniusNorm) = algebraMap ℂ FrobeniusNorm 1728 from (map_ofNat _ _).symm,
      ← toM_const, ← toM_mul (const_mem2 _) (EntrywiseAnalyticAt.pow_mem hQ 3),
      toM_inj (EntrywiseAnalyticAt.mul_mem hj hQR) (EntrywiseAnalyticAt.mul_mem (const_mem2 _) (EntrywiseAnalyticAt.pow_mem hQ 3))]
    funext s
    have h1 := (hDerivRel s).2.2.2.2
    have h2 : e4Vals s ^ 3 - e6Vals s ^ 2 ≠ 0 := sub_ne_zero.2 (hDerivRel s).2.2.2.1
    show ModularFiniteness.jComplex (f s) * (e4Vals s ^ 3 - e6Vals s ^ 2) = 1728 * e4Vals s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section GermAux

variable {n : ℕ}

def hFixZ (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ModularFiniteness.Z.Germs FrobeniusNorm :=
  ((fun m => toM (ζ m i) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)
def transformedArcGerm (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ModularFiniteness.Z.Germs FrobeniusNorm :=
  ((fun m => toM (hTendstoF (ζ m i)) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)
def germSequence (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ModularFiniteness.Z.Germs FrobeniusNorm :=
  ((fun m => toM (hDecomp8 EisensteinSeries.E2 (ζ m i)) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)
def scaleMat (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ModularFiniteness.Z.Germs FrobeniusNorm :=
  ((fun m => toM (hDecomp8 (⇑ModularForm.E₄) (ζ m i)) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)
def scaleMatReal (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ModularFiniteness.Z.Germs FrobeniusNorm :=
  ((fun m => toM (hDecomp8 (⇑ModularForm.E₆) (ζ m i)) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)
def fixCoord (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ModularFiniteness.Z.Germs FrobeniusNorm :=
  ((fun m => toM (fun s => ModularFiniteness.jComplex (ζ m i s)) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)

end GermAux

theorem not_algIndependent_of_trdeg_le_one {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : ModularFiniteness.growthRate C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have hUVEq := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd hUVEq (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (ModularFiniteness.S.AlgebraicMatroidTrdeg.comap_matroid_indep_iff (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold ModularFiniteness.growthRate at h
  rw [h3] at h
  norm_num at h

theorem algIndependent_smul_pair {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem degreeOf_sum_monomial_le (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, hsMem⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset hsMem
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem exists_eventual_poly_relation [IsDomain EntrywiseAnalyticAt] (hInvPeriod : GermPolynomialTransfer) (w : ℕ → Fin 2 → FrobeniusNorm)
    (G : MvPolynomial (Fin 2) (ModularFiniteness.Z.Germs ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (germMap (algebraMap ℂ FrobeniusNorm))
      (fun j => ((fun m => w m j : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ FrobeniusNorm) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : ModularFiniteness.Z.Germs ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have hSumEq40 : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := hInvPeriod ℂ FrobeniusNorm (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ)) ≠ 0 := by
    rw [hSumEq40]; exact hG
  have hEvalEq : MvPolynomial.eval₂ (germMap (algebraMap ℂ FrobeniusNorm))
      (fun j => ((fun m => w m j : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ)) = 0 := by
    rw [hSumEq40]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 hEvalEq)).mono fun m hm => hm⟩

theorem eval_zero_of_toM_relation {fa fb : OpenUnitInterval → ℂ} (ha : fa ∈ EntrywiseAnalyticAt) (hb : fb ∈ EntrywiseAnalyticAt)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ FrobeniusNorm) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j ∈ EntrywiseAnalyticAt := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := eval_mem_and_toM_eval P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (toM_eq_zero_iff hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem germ_arc_modular_dichotomy [IsDomain EntrywiseAnalyticAt] (hModularFinite : ModularFiniteness.DifferentialModularRankDichotomy) (h2b : closureStep) (hInput44 : GermDerivationConstants) (hInvPeriod : GermPolynomialTransfer)
    (h2f : UltrafilterFiniteRangeConst) (hModularP : AnalyticFractionDerivation) (h4 : eisensteinAnalyticity) (hStepInput6 : HeightSizeComparisons) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → OpenUnitInterval → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ EntrywiseAnalyticAt ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := (germMap (algebraMap ℂ FrobeniusNorm)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ ModularFiniteness.growthRate (ModularFiniteness.Z.Germs ℂ) (transformedArcGerm ζ '' ↑U) + ModularFiniteness.growthRate (ModularFiniteness.Z.Germs ℂ) (fixCoord ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        IsModularRelated N (ModularFiniteness.jComplex (ζ m i s)) (ModularFiniteness.jComplex (ζ m k s)) := by
  letI : Algebra (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := (germMap (algebraMap ℂ FrobeniusNorm)).toAlgebra
  have hExistsDerivation : ∃ D : Derivation ℂ FrobeniusNorm FrobeniusNorm, (∀ f : EntrywiseAnalyticAt, ∃ g : EntrywiseAnalyticAt, (g : OpenUnitInterval → ℂ) = intervalDeriv f ∧
      D (algebraMap EntrywiseAnalyticAt FrobeniusNorm f) = algebraMap EntrywiseAnalyticAt FrobeniusNorm g) ∧
      ∀ u : FrobeniusNorm, D u = 0 → ∃ c : ℂ, algebraMap ℂ FrobeniusNorm c = u := by
    unfold AnalyticFractionDerivation at hModularP
    exact hModularP
  obtain ⟨D_one_pos, hClosed25, hKerSpec⟩ := hExistsDerivation
  have hKerConst : ∀ f : ModularFiniteness.Z.Germs FrobeniusNorm, Filter.Germ.map D_one_pos f = 0 → ∃ c : ModularFiniteness.Z.Germs ℂ, algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) c = f :=
    fun f hf => hInput44 ℂ FrobeniusNorm D_one_pos hKerSpec f hf
  haveI : IsAlgClosed (ModularFiniteness.Z.Germs ℂ) := h2b ℂ
  haveI : CharZero (ModularFiniteness.Z.Germs ℂ) := by
    letI : Algebra ℂ (ModularFiniteness.Z.Germs ℂ) := constGerm.toAlgebra
    exact charZero_of_injective_algebraMap constGerm.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hGermNe : ∀ i : U, Filter.Germ.map D_one_pos (transformedArcGerm ζ i.1) ≠ 0 := by
    intro i h0
    rw [transformedArcGerm, Filter.Germ.map_coe, germ_eq_zero_iff2] at h0
    obtain ⟨m, hm0, hProps7⟩ := (h0.and hg).exists
    obtain ⟨hmem, hMapAux4, s, s', hss⟩ := hProps7 i.1 i.2
    have ht := (ramanujan_relations_toM h4 D_one_pos hClosed25 hmem hMapAux4).1
    have hMapZero : D_one_pos (toM (hTendstoF (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := hKerSpec _ hMapZero
    rw [← toM_const, toM_inj (const_mem2 c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [hTendstoF] at e1 e2
    have hScaleEq : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at hScaleEq
    exact mul_left_cancel₀ hκ hScaleEq
  have hQR : ∀ i : U, scaleMat ζ i.1 ^ 3 ≠ scaleMatReal ζ i.1 ^ 2 := by
    intro i h0
    rw [scaleMat, scaleMatReal, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, hProps7⟩ := (h0.and hg).exists
    obtain ⟨hmem, hMapAux4, -⟩ := hProps7 i.1 i.2
    have h1 := (ramanujan_relations_toM h4 D_one_pos hClosed25 hmem hMapAux4).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have hFourEq : (4 : ModularFiniteness.Z.Germs FrobeniusNorm) = ((fun _ => (4 : FrobeniusNorm) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) := rfl
  have hSixEq : (6 : ModularFiniteness.Z.Germs FrobeniusNorm) = ((fun _ => (6 : FrobeniusNorm) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) := rfl
  have h1728 : (1728 : ModularFiniteness.Z.Germs FrobeniusNorm) = ((fun _ => (1728 : FrobeniusNorm) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) := rfl
  have heqs : ∀ i : U, Filter.Germ.map D_one_pos (germSequence ζ i.1) =
        Filter.Germ.map D_one_pos (transformedArcGerm ζ i.1) * (germSequence ζ i.1 ^ 2 - scaleMat ζ i.1) ∧
      Filter.Germ.map D_one_pos (scaleMat ζ i.1) =
        Filter.Germ.map D_one_pos (transformedArcGerm ζ i.1) * (4 * (germSequence ζ i.1 * scaleMat ζ i.1 - scaleMatReal ζ i.1)) ∧
      Filter.Germ.map D_one_pos (scaleMatReal ζ i.1) =
        Filter.Germ.map D_one_pos (transformedArcGerm ζ i.1) * (6 * (germSequence ζ i.1 * scaleMatReal ζ i.1 - scaleMat ζ i.1 ^ 2)) := by
    intro i
    simp only [germSequence, transformedArcGerm, scaleMat, scaleMatReal, Filter.Germ.map_coe, hFourEq, hSixEq, ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (ramanujan_relations_toM h4 D_one_pos hClosed25 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (ramanujan_relations_toM h4 D_one_pos hClosed25 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (ramanujan_relations_toM h4 D_one_pos hClosed25 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have hFixEq : ∀ i : U, ModularFiniteness.jInvariantFromQR (fun i : U => scaleMat ζ i.1) (fun i : U => scaleMatReal ζ i.1) i = fixCoord ζ i.1 := by
    intro i
    simp only [ModularFiniteness.jInvariantFromQR, scaleMat, scaleMatReal, fixCoord, h1728, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((ramanujan_relations_toM h4 D_one_pos hClosed25 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := Algebra.toModule
  rcases hModularFinite (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm)
      { toFun := Filter.Germ.map D_one_pos
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => D_one_pos.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show D_one_pos (algebraMap ℂ FrobeniusNorm (c m) * f m) = algebraMap ℂ FrobeniusNorm (c m) * D_one_pos (f m)
            rw [← Algebra.smul_def, D_one_pos.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D_one_pos.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => D_one_pos.leibniz (f m) (g m)) } hKerConst U (fun i => transformedArcGerm ζ i.1) (fun i => germSequence ζ i.1)
      (fun i => scaleMat ζ i.1) (fun i => scaleMatReal ζ i.1) hGermNe hQR heqs with h1 | ⟨i, k, hik, hIK2, hrX⟩
  · left
    have e1 : Set.range (fun i : U => transformedArcGerm ζ i.1) = transformedArcGerm ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (ModularFiniteness.jInvariantFromQR (fun i : U => scaleMat ζ i.1) (fun i : U => scaleMatReal ζ i.1)) =
        fixCoord ζ '' ↑U := by
      rw [show ModularFiniteness.jInvariantFromQR (fun i : U => scaleMat ζ i.1) (fun i : U => scaleMatReal ζ i.1) =
        fun i : U => fixCoord ζ i.1 from funext hFixEq]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [hFixEq, hFixEq] at hrX
    have hY := not_algIndependent_of_trdeg_le_one _ _ hrX
    have hNe := not_algIndependent_of_trdeg_le_one _ _ hIK2
    have hκ' : (constGerm (2 * Real.pi * Complex.I / 12) : ModularFiniteness.Z.Germs ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have hEventually : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ EntrywiseAnalyticAt) →
        transformedArcGerm ζ j = algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) (constGerm (2 * Real.pi * Complex.I / 12)) * hFixZ ζ j := by
      intro j hj
      have e : algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) (constGerm (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ FrobeniusNorm (2 * Real.pi * Complex.I / 12) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) := rfl
      rw [e, transformedArcGerm, hFixZ, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (hTendstoF (ζ m j)) = algebraMap ℂ FrobeniusNorm (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← toM_const, ← toM_mul (const_mem2 _) hm]
      congr 1
      funext s
      simp only [hTendstoF, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ EntrywiseAnalyticAt := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ EntrywiseAnalyticAt := hg.mono fun m hm => (hm k.1 k.2).1
    have hNotIndep : ¬ AlgebraicIndependent (ModularFiniteness.Z.Germs ℂ) ![hFixZ ζ i.1, hFixZ ζ k.1] := by
      intro hind
      apply hNe
      have h5 := algIndependent_smul_pair _ hκ' _ _ hind
      rwa [← hEventually i.1 hi, ← hEventually k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY hNotIndep
    push Not at hY hNotIndep
    obtain ⟨G, hGEval, hGNonzero⟩ := hY
    obtain ⟨H, hHEval, hHNonzero⟩ := hNotIndep
    rw [MvPolynomial.aeval_def] at hGEval hHEval
    obtain ⟨cG, hcG⟩ := exists_eventual_poly_relation hInvPeriod (fun m => ![toM (fun s => ModularFiniteness.jComplex (ζ m i.1 s)),
      toM (fun s => ModularFiniteness.jComplex (ζ m k.1 s))]) G hGNonzero (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => ModularFiniteness.jComplex (ζ m i.1 s)),
            toM (fun s => ModularFiniteness.jComplex (ζ m k.1 s))] : Fin 2 → FrobeniusNorm) j : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)) =
            ![fixCoord ζ i.1, fixCoord ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hGEval)
    obtain ⟨cH, hcH⟩ := exists_eventual_poly_relation hInvPeriod (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H hHNonzero (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → FrobeniusNorm) j :
            ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)) = ![hFixZ ζ i.1, hFixZ ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hHEval)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, IsModularRelated N.1 (ModularFiniteness.jComplex (ζ m i.1 s)) (ModularFiniteness.jComplex (ζ m k.1 s)) := by
      refine (hcG.and (hcH.and hg)).mono fun m hm => ?_
      obtain ⟨⟨hGNonneg2, hGAux⟩, ⟨hMapNe, hHarmonic⟩, hm⟩ := hm
      obtain ⟨hmi, hMiAux, hMiNorm⟩ := hm i.1 i.2
      obtain ⟨hAuxBound, hMkAux, hNormEq⟩ := hm k.1 k.2
      obtain ⟨N, hNSpec, hN⟩ := hStepInput6 (ζ m i.1) (ζ m k.1) hmi hAuxBound hMiAux hMkAux hMiNorm hNormEq _ _ hMapNe hGNonneg2
        (eval_zero_of_toM_relation hmi hAuxBound _ hHarmonic)
        (eval_zero_of_toM_relation (j_comp_mem_analytic h4 hmi hMiAux) (j_comp_mem_analytic h4 hAuxBound hMkAux) _ hGAux)
      exact ⟨⟨N, Nat.lt_succ_of_le (hNSpec.trans (degreeOf_sum_monomial_le _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := fixed_data_transfer h2f hfin
    exact ⟨N.1, hN⟩

theorem int_mul_add_ne_zero {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have hMapAux4 : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 hMapAux4 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem row_one_ne_zero_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hDetNe21 : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at hDetNe21
  simp at hDetNe21

theorem col_zero_ne_zero_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hDetNe21 : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at hDetNe21
  simp at hDetNe21

theorem const_iff_const_of_mobius {f g : OpenUnitInterval → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hDetNe21 : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (int_mul_add_ne_zero (hfi s) (row_one_ne_zero_of_det_pos hDetNe21))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (int_mul_add_ne_zero (hgi s) (col_zero_ne_zero_of_det_pos hDetNe21))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem scaledArcGerm_eq_const_mul {n : ℕ} (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ EntrywiseAnalyticAt) :
    transformedArcGerm ζ j = germMap (algebraMap ℂ FrobeniusNorm) (constGerm (2 * Real.pi * Complex.I / 12)) * hFixZ ζ j := by
  have e : germMap (algebraMap ℂ FrobeniusNorm) (constGerm (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ FrobeniusNorm (2 * Real.pi * Complex.I / 12) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) := rfl
  rw [e, transformedArcGerm, hFixZ, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (hTendstoF (ζ m j)) = algebraMap ℂ FrobeniusNorm (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← toM_const, ← toM_mul (const_mem2 _) hm]
  congr 1
  funext s
  simp only [hTendstoF, Pi.mul_apply]
  ring

theorem germ_rel_of_const_shift [IsDomain EntrywiseAnalyticAt] {n : ℕ} (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ EntrywiseAnalyticAt ∧ ζ m i0 ∈ EntrywiseAnalyticAt ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := (germMap (algebraMap ℂ FrobeniusNorm)).toAlgebra
    ∀ K : IntermediateField (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm), hFixZ ζ i0 ∈ K → hFixZ ζ i ∈ K := by
  letI : Algebra (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := (germMap (algebraMap ℂ FrobeniusNorm)).toAlgebra
  intro K h0
  obtain ⟨cm, hcm⟩ := eventually_exists_choice (Q := fun m (c : ℂ) => ζ m i ∈ EntrywiseAnalyticAt ∧ ζ m i0 ∈ EntrywiseAnalyticAt ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : hFixZ ζ i = hFixZ ζ i0 + algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((cm : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ FrobeniusNorm (cm m) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm)
    rw [hFixZ, hFixZ, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine hcm.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ FrobeniusNorm (cm m)
    rw [← toM_const, ← toM_add h2 (const_mem2 _), toM_inj h1 (EntrywiseAnalyticAt.add_mem h2 (const_mem2 _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem germ_rel_of_mobius_relation [IsDomain EntrywiseAnalyticAt] {n : ℕ} (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ EntrywiseAnalyticAt ∧ ζ m k ∈ EntrywiseAnalyticAt ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := (germMap (algebraMap ℂ FrobeniusNorm)).toAlgebra
    ∀ K : IntermediateField (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm), hFixZ ζ k ∈ K → hFixZ ζ i ∈ K := by
  letI : Algebra (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := (germMap (algebraMap ℂ FrobeniusNorm)).toAlgebra
  intro K hk
  obtain ⟨gm, hgm⟩ := eventually_exists_choice (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ EntrywiseAnalyticAt ∧
    ζ m k ∈ EntrywiseAnalyticAt ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((u : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) =
      ((fun m => algebraMap ℂ FrobeniusNorm (u m) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) := fun u => rfl
  have hden : algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((fun m => (gm m 0 0 : ℂ) : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) -
      algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((fun m => (gm m 1 0 : ℂ) : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) * hFixZ ζ k ≠ 0 := by
    rw [hcst, hcst, hFixZ, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [germ_eq_zero_iff2] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', hMapAux4, hDetNe21, -⟩ := hm
    have hw : algebraMap ℂ EntrywiseAnalyticAt (gm m 0 0 : ℂ) - algebraMap ℂ EntrywiseAnalyticAt (gm m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : EntrywiseAnalyticAt) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : EntrywiseAnalyticAt => (w : OpenUnitInterval → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (gm m 0 0 : ℂ) - (gm m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact int_mul_add_ne_zero (hMapAux4 _) (col_zero_ne_zero_of_det_pos hDetNe21) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective EntrywiseAnalyticAt FrobeniusNorm
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← toM_of_mem hk']
    exact hm0
  have hnum : hFixZ ζ i * (algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((fun m => (gm m 0 0 : ℂ) : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) -
      algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((fun m => (gm m 1 0 : ℂ) : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) * hFixZ ζ k) =
      algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((fun m => (gm m 1 1 : ℂ) : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) * hFixZ ζ k -
      algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) ((fun m => (gm m 0 1 : ℂ) : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) := by
    rw [hcst, hcst, hcst, hcst, hFixZ, hFixZ, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : EntrywiseAnalyticAt) * (algebraMap ℂ EntrywiseAnalyticAt (gm m 0 0 : ℂ) -
        algebraMap ℂ EntrywiseAnalyticAt (gm m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : EntrywiseAnalyticAt)) =
        algebraMap ℂ EntrywiseAnalyticAt (gm m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : EntrywiseAnalyticAt) - algebraMap ℂ EntrywiseAnalyticAt (gm m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((gm m 0 0 : ℂ) - (gm m 1 0 : ℂ) * ζ m k s) =
        (gm m 1 1 : ℂ) * ζ m k s - (gm m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap EntrywiseAnalyticAt FrobeniusNorm) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ FrobeniusNorm _ - algebraMap ℂ FrobeniusNorm _ * toM (ζ m k)) =
      algebraMap ℂ FrobeniusNorm _ * toM (ζ m k) - algebraMap ℂ FrobeniusNorm _
    rw [toM_of_mem hi, toM_of_mem hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def isDefinedAtLevel {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n)
    (generators6 : Finset (MvPolynomial (Fin n) K0)) (basePoint12 : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → OpenUnitInterval → ℂ) : Prop :=
  GradedPairingData T fiberTranslationCentralizer a basePoint12 ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ fiberTranslationCentralizer).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, IsModularRelated N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval basePoint12 G = 0) ∧
  x0 ∈ ModularFiniteness.commonZeros (baseChangeGenerators generators6) ∧
  (∀ (N : ℕ) (i k : Fin n), IsModularRelated N (x0 i) (x0 k) → IsModularRelated N (basePoint12 i) (basePoint12 k)) ∧
  (∀ i, ζ i ∈ EntrywiseAnalyticAt) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => ModularFiniteness.jComplex (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : OpenUnitInterval, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), IsModularRelated N (x0 i) (x0 k) →
    ∀ s, IsModularRelated N (ModularFiniteness.jComplex (ζ i s)) (ModularFiniteness.jComplex (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, IsModularRelated N (ModularFiniteness.jComplex (ζ i s)) (ModularFiniteness.jComplex (ζ k s))) →
    IsModularRelated N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, ModularFiniteness.jComplex (ζ i s) = basePoint12 i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : OpenUnitInterval, ζ i s = ζ i s')


theorem exists_level_data (hConstruct6 : hMulLe17) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T fiberTranslationCentralizer : Finset (Fin n))
    (a : Fin n → Fin n) (generators6 : Finset (MvPolynomial (Fin n) K0)) (basePoint12 : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : GradedPairingData T fiberTranslationCentralizer a basePoint12) (h3 : ArcTranscendenceData K0 T fiberTranslationCentralizer a (baseChangeGenerators generators6) z basePoint12) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → OpenUnitInterval → ℂ), isDefinedAtLevel K0 T fiberTranslationCentralizer a generators6 basePoint12 J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty OpenUnitInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, hDisjoint12, hrel, -, hISubset3, hIndexBound23, hcard, hCardAux6, hXSpec, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      basePoint12 '' (J : Set (Fin n)) → y ∈ baseFieldWithFixedCoords K0 basePoint12 J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ baseFieldWithFixedCoords K0 basePoint12 J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ baseFieldWithFixedCoords K0 basePoint12 J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, basePoint12 i ∈ baseFieldWithFixedCoords K0 basePoint12 J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, hZetaTendsto, hZetaMem, hZetaLim, hZetaAux6, hZetaSpec4⟩ := hConstruct6 (↥(baseFieldWithFixedCoords K0 basePoint12 J)) n x0 I hIndexBound23 hind halg
  let inclusionHom : K0 →+* baseFieldWithFixedCoords K0 basePoint12 J := (IntermediateField.inclusion hK0).toRingHom
  have hEvalTransfer : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map inclusionHom G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : OpenUnitInterval, ζ i s = ζ i s'), x0, ζ,
    hS, hDisjoint12, hISubset3, hIndexBound23, hcard, ?_, ?_, hCardAux6, ?_, hZetaTendsto, hZetaMem, ?_, hZetaAux6, hZetaSpec4, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hNotMem48, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨hNotMem48, N, hN⟩
  · intro G hG
    rw [← hEvalTransfer basePoint12 G]
    exact hF _ (by rw [hEvalTransfer]; exact hG)
  · intro N i k hN
    exact isModularRelated_of_vanishing_ideal ModularUnlikelyIntersections.C.field_embedding_transfer4 hQb (ι := Unit) (fun _ => x0) basePoint12
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← hEvalTransfer x0 G]
    simp only [← hEvalTransfer _ G]
    exact hZetaLim _
  · intro N i k hN s
    exact isModularRelated_of_vanishing_ideal ModularUnlikelyIntersections.C.field_embedding_transfer4 hQb (ι := Unit) (fun _ => x0)
      (fun i => ModularFiniteness.jComplex (ζ i s)) (fun F hF0 => (hZetaLim F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact isModularRelated_of_vanishing_ideal ModularUnlikelyIntersections.C.field_embedding_transfer4 hQb (ι := OpenUnitInterval) (fun s i => ModularFiniteness.jComplex (ζ i s)) x0
      (fun F hF0 => (hZetaLim F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (baseFieldWithFixedCoords K0 basePoint12 J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨basePoint12 i, hxJ i hi⟩ : baseFieldWithFixedCoords K0 basePoint12 J)
    have hc : algebraMap (baseFieldWithFixedCoords K0 basePoint12 J) ℂ ⟨basePoint12 i, hxJ i hi⟩ = basePoint12 i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, hXSpec i hi, sub_self]
    have h1 := (hZetaLim F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem aeval_eq_zero_of_mem_span3 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (generators6 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ ModularFiniteness.commonZeros (baseChangeGenerators generators6))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ baseChangeGenerators generators6 := by
      unfold baseChangeGenerators
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem trdeg_add_le_union {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    ModularFiniteness.growthRate C A + ModularFiniteness.growthRate K B ≤ ModularFiniteness.growthRate K (A ∪ B) := by
  rw [ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_tower_formula_holds K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let adjoinToRange : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp adjoinToRange).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_base_extension_le_holds (IntermediateField.adjoin K B) C F A

theorem toM_j_poly_eq_zero_iff (h4 : eisensteinAnalyticity) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → OpenUnitInterval → ℂ)
    (hA : ∀ i, ζ i ∈ EntrywiseAnalyticAt) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ FrobeniusNorm) (fun i => toM (fun s => ModularFiniteness.jComplex (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => ModularFiniteness.jComplex (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => ModularFiniteness.jComplex (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ EntrywiseAnalyticAt ∧
      MvPolynomial.eval₂ (algebraMap ℂ FrobeniusNorm) (fun i => toM (fun s => ModularFiniteness.jComplex (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => ModularFiniteness.jComplex (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    eval_mem_and_toM_eval _ (fun i s => ModularFiniteness.jComplex (ζ i s)) (fun i => j_comp_mem_analytic h4 (hA i) (hIm i))
  rw [heq, toM_eq_zero_iff hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem trdeg_image_finset_le_card {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : ModularFiniteness.growthRate C (f '' ↑S) ≤ S.card :=
  (degree_le_encard _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem dimension_bound_holds (h2b : closureStep) (hInput44 : GermDerivationConstants) (hInvPeriod : GermPolynomialTransfer) (h2f : UltrafilterFiniteRangeConst) (h3a : AnalyticAlgebraIsDomain) (hBase43 : countableZeros)
    (hModularP : AnalyticFractionDerivation) (h4 : eisensteinAnalyticity) (hStepInput6 : HeightSizeComparisons) (hConstruct6 : hMulLe17) : DimensionBoundStatement := by
  classical
  intro hModularFinite n hNPos K0 hK0 x r hx T fiberTranslationCentralizer a generators6 hDominant hSumEq40 hRest
  haveI : IsDomain EntrywiseAnalyticAt := h3a
  letI iC : Algebra (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) := (germMap (algebraMap ℂ FrobeniusNorm)).toAlgebra
  letI iK : Algebra K0 (ModularFiniteness.Z.Germs ℂ) := (constGerm.comp (algebraMap K0 ℂ)).toAlgebra
  letI instAlgebraK : Algebra K0 (ModularFiniteness.Z.Germs FrobeniusNorm) :=
    ((germMap (algebraMap ℂ FrobeniusNorm)).comp (constGerm.comp (algebraMap K0 ℂ))).toAlgebra
  haveI scalarTower : @IsScalarTower K0 (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hEventuallySets : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → OpenUnitInterval → ℂ),
        isDefinedAtLevel K0 T fiberTranslationCentralizer a generators6 (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine hRest.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := exists_level_data hConstruct6 K0 T fiberTranslationCentralizer a generators6 (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, hData⟩ := fixed_data_transfer h2f hEventuallySets
  obtain ⟨xz, hxz⟩ := eventually_exists_choice (β := (Fin n → ℂ) × (Fin n → OpenUnitInterval → ℂ))
    (Q := fun m p => isDefinedAtLevel K0 T fiberTranslationCentralizer a generators6 (x m) J T1 I b J' p.1 p.2)
    (hData.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → OpenUnitInterval → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, isDefinedAtLevel K0 T fiberTranslationCentralizer a generators6 (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, hDisjoint12, hISubset3, hIndexBound23, hcard, hSizeEq, -, -, -, -, -, -, hRelData, -, -, -, -, hJPrime⟩ := hm0
  have hNotJMem : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (hSizeEq i hi).1
  have hJSubJPrime : ∀ i ∈ J, i ∈ J' := fun i hi => (hJPrime i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi hIndexJ
    rcases (hJPrime i).1 hIndexJ with h | h
    · exact Finset.disjoint_left.1 hDisjoint12 (hISubset3 hi) h
    · obtain ⟨s, s', hss⟩ := hRelData i hi
      exact hss (h s s')
  have hEventuallyMem : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ EntrywiseAnalyticAt ∧ ζ m (b i) ∈ EntrywiseAnalyticAt ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, hLocal48, -, -, -, hA, hIm, -, -, -, hImSpec, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := hLocal48 i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), exists_mobius_of_related_j_arcs hBase43 ModularUnlikelyIntersections.J.mobius_of_isogeny_spec (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (hImSpec N i (b i) hN)⟩
  have hMemIff6 : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (hEventuallyMem i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, hMemA, hMemB, g, hDetNe21, hrel⟩ := hmb
    have hNotMem48 : b i ∉ J := Finset.disjoint_left.1 hDisjoint12 (hNotJMem i hi)
    rw [hJ', hJ']
    simp only [hi, hNotMem48, false_or]
    exact const_iff_const_of_mobius hMemA hMemB g hDetNe21 hrel
  obtain ⟨i0, hi0⟩ := hIndexBound23
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 hi0)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ EntrywiseAnalyticAt ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases germ_arc_modular_dichotomy hModularFinite h2b hInput44 hInvPeriod h2f hModularP h4 hStepInput6 U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, hNm⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, hSpec, -, -⟩ := hm
    exact hnot (h5 N i k (hSpec N i k hNm))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have hFixMemAdjoin : ∀ i ∈ T1, i ∉ J' →
      hFixZ ζ i ∈ IntermediateField.adjoin (ModularFiniteness.Z.Germs ℂ) (hFixZ ζ '' ↑B) := by
    intro i hi hEmbMem
    by_cases hIMem10 : i ∈ I
    · refine germ_rel_of_const_shift ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i hIMem10 i0 hi0⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [hEmbMem, hIMem10]⟩), rfl⟩
  have hAlgebraicU : ∀ i ∈ U, hFixZ ζ i ∈ IntermediateField.adjoin (ModularFiniteness.Z.Germs ℂ) (hFixZ ζ '' ↑B) := by
    intro i hiU
    have hEmbMem := (hU i).1 hiU
    by_cases hiMem4 : i ∈ T1
    · exact hFixMemAdjoin i hiMem4 hEmbMem
    · have hiNotJ : i ∉ J := fun h => hEmbMem (hJSubJPrime i h)
      have hk := hFixMemAdjoin (b i) (hNotJMem i hiNotJ) (fun h => hEmbMem ((hMemIff6 i hiNotJ).2 h))
      exact germ_rel_of_mobius_relation ζ i (b i) ((hEventuallyMem i hiNotJ).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have hRankLeCard : ModularFiniteness.growthRate (ModularFiniteness.Z.Germs ℂ) (transformedArcGerm ζ '' ↑U) ≤ B.card := by
    refine (trdeg_le_encard_of_mem_adjoin (transformedArcGerm ζ '' ↑U) (hFixZ ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (hFixZ ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [scaledArcGerm_eq_const_mul ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (hAlgebraicU i hi)
  have hEvalIff : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (germPoint x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (ModularFiniteness.Z.Germs ℂ) = constGerm.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show germPoint x = fun j => ((fun m => x m j : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ) from rfl,
      eval_germ _ (RingHom.id ℂ) constGerm (fun _ => rfl) x, germ_eq_zero_iff2]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have hEvalIffZeta : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (fixCoord ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (ModularFiniteness.Z.Germs FrobeniusNorm) =
        ((germMap (algebraMap ℂ FrobeniusNorm)).comp constGerm).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show fixCoord ζ = fun i =>
        ((fun m => toM (fun s => ModularFiniteness.jComplex (ζ m i s)) : ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) from rfl,
      eval_germ _ (algebraMap ℂ FrobeniusNorm) ((germMap (algebraMap ℂ FrobeniusNorm)).comp constGerm) (fun _ => rfl),
      germ_eq_zero_iff2]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, hPMaximal3⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, hIff8, -, -, -, -, -, -⟩ := hPMaximal3
      exact (hIff8 G).1 ((toM_j_poly_eq_zero_iff h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, hPMaximal3⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, hIff8, -, -, -, -, -, -⟩ := hPMaximal3
      exact (toM_j_poly_eq_zero_iff h4 (ζ m) hA hIm G).2 ((hIff8 G).2 hm)
  have hEvalIffZeta2 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (fixCoord ζ) G = 0 ↔
      MvPolynomial.aeval (germPoint x) G = 0 := by
    intro G
    rw [hEvalIffZeta, hEvalIff]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0)) := (hSumEq40 G).1 h
      exact hP.mono fun m hm => aeval_eq_zero_of_mem_span3 generators6 (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have hFieldStep := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_invariant_under_relations_holds K0 (ModularFiniteness.Z.Germs FrobeniusNorm) (ModularFiniteness.Z.Germs ℂ) (Fin n) (fixCoord ζ) (germPoint x) hEvalIffZeta2
  have hB : fixCoord ζ '' ↑J' ⊆ Set.range (algebraMap (ModularFiniteness.Z.Germs ℂ) (ModularFiniteness.Z.Germs FrobeniusNorm)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => ModularFiniteness.jComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : ModularFiniteness.Z.Germs ℂ), ?_⟩
    show ((fun m => algebraMap ℂ FrobeniusNorm (ModularFiniteness.jComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → FrobeniusNorm) : ModularFiniteness.Z.Germs FrobeniusNorm) = fixCoord ζ i
    rw [fixCoord, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => ModularFiniteness.jComplex (ζ m i s)) =
        fun _ => ModularFiniteness.jComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with hIndexJ | hc
      · rw [hJx i hIndexJ s, hJx i hIndexJ]
      · rw [hc s]
    show algebraMap ℂ FrobeniusNorm _ = toM _
    rw [hconst, toM_const]
  have hunion : fixCoord ζ '' ↑U ∪ fixCoord ζ '' ↑J' = fixCoord ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have hAdjoinAux2 := trdeg_add_le_union (K := K0) (C := ModularFiniteness.Z.Germs ℂ) (F := ModularFiniteness.Z.Germs FrobeniusNorm) (fixCoord ζ '' ↑U) (fixCoord ζ '' ↑J') hB
  rw [hunion] at hAdjoinAux2

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 hi0 (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have hPropX : isGenericRankSequence K0 x' (((J \ fiberTranslationCentralizer).image a).card + (T1 ∩ J').card) 0 := by
    unfold isGenericRankSequence
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, hLocal48, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let indexSet : Finset (Fin n) := ((J \ fiberTranslationCentralizer).image a).image
        (fun k => if h : ∃ i ∈ J \ fiberTranslationCentralizer, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ indexSet), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ indexSet)).card ≤ indexSet.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have hEmbMem : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases hiNotJ : e i' ∈ J
        · by_cases hInCentralizer : e i' ∈ fiberTranslationCentralizer
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 hInCentralizer, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ fiberTranslationCentralizer, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨hiNotJ, hInCentralizer⟩, rfl⟩
            obtain ⟨hc1, hcSpec⟩ := hex.choose_spec
            obtain ⟨j'', hPre⟩ := hpre _ (hJSubJPrime _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hPre]
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hiNotJ, hInCentralizer⟩), dif_pos hex⟩
            · obtain ⟨-, -, N1, hN1⟩ := hS.2.2.2 (e i') hInCentralizer
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [hcSpec] at hN2
              obtain ⟨K, hK⟩ := ModularUnlikelyIntersections.J.isogeny_trans_spec N2 N1 _ _ _ (ModularUnlikelyIntersections.J.isogeny_symm_spec _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show IsModularRelated K (x m (e j'')) (x m (e i'))
              rw [hPre]
              exact hK
        · right
          have hNotMem48 := (hMemIff6 (e i') hiNotJ).1 hEmbMem
          obtain ⟨j'', hPre⟩ := hpre _ hNotMem48
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hPre]
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hNotJMem _ hiNotJ, hNotMem48⟩)
          · obtain ⟨-, N, hN⟩ := hLocal48 (e i') hiNotJ
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show IsModularRelated N (x m (e j'')) (x m (e i'))
            rw [hPre]
            exact ModularUnlikelyIntersections.J.isogeny_symm_spec _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have hSmallerCase := hNPos J'.card hlt K0 hK0 x' _ 0 hPropX
  have hrange : Set.range (germPoint x') = germPoint x '' ↑J' := by
    rw [show germPoint x' = germPoint x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : germTrdeg K0 (Set.range (germPoint x')) = ModularFiniteness.growthRate K0 (fixCoord ζ '' ↑J') := by
    rw [hrange, hFieldStep]
    rfl
  have hRankEq : germTrdeg K0 (Set.range (germPoint x)) = ModularFiniteness.growthRate K0 (fixCoord ζ '' Set.univ) := by
    rw [← Set.image_univ, hFieldStep]
    rfl
  rw [hRankEq]
  rw [hv'] at hSmallerCase
  have hRankU : ModularFiniteness.growthRate (ModularFiniteness.Z.Germs ℂ) (fixCoord ζ '' ↑U) ≤ U.card := trdeg_image_finset_le_card _ _
  have hRankJPrime : ModularFiniteness.growthRate K0 (fixCoord ζ '' ↑J') ≤ J'.card := trdeg_image_finset_le_card _ _
  have hRankLe : ModularFiniteness.growthRate K0 (fixCoord ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (trdeg_image_finset_le_card _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have hCardLe : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi hIMem10 => hIJ' i hIMem10 (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨hISubset3 h, Finset.mem_union_right _ h⟩
  have hCardUnion : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize ModularFiniteness.growthRate (ModularFiniteness.Z.Germs ℂ) (transformedArcGerm ζ '' ↑U) = toReal2 at h1 hRankLeCard
  generalize ModularFiniteness.growthRate (ModularFiniteness.Z.Germs ℂ) (fixCoord ζ '' ↑U) = yR at h1 hAdjoinAux2 hRankU
  generalize ModularFiniteness.growthRate K0 (fixCoord ζ '' ↑J') = dimBound at hAdjoinAux2 hSmallerCase hRankJPrime
  generalize ModularFiniteness.growthRate K0 (fixCoord ζ '' Set.univ) = basisElement at hAdjoinAux2 hRankLe ⊢
  lift toReal2 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hRankLeCard
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hRankU
  lift dimBound to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hRankJPrime
  lift basisElement to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hRankLe
  norm_cast at h1 hRankLeCard hAdjoinAux2 hSmallerCase ⊢
  omega

end

end ModularFiniteness.Z.ArcTranscendenceStep
