import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF Fresh)
open AbcNumberFields.E.Scale (app)

namespace LiftPush

variable {𝒜 : Type}

def pushMap (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem onto_pushMap (u : ℕ) : Onto (pushMap (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [pushMap, Pi.add_apply]
    ring
  · funext α
    simp [pushMap]

theorem pulls_pushMap [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    Pulls (pushMap u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨onto_pushMap u, fun _ v => ?_⟩
  simp only [form, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, pushMap,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem jointLaw_close_zero_of_eq_prod_boxes {β : Type} [Fintype β] {V : β → IVar} {w : β → ℝ} {I : Finset Name}
    (h : Fresh V w I) : IsConfiguration₂ V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, totalVariation_self])⟩

end LiftPush

open LiftPush in
theorem liftPushOf : LiftPushOf := by
  intro pairCountingLawsOf representativeMoveLawsOf boxFacts scaleBox finish A n L hL 𝒜 _ _ z z₁ w a u D c hok hu hz hlift
    Z hZ
  obtain ⟨-, -, -, -, -, -, -, freshExists, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hatMono, -, -, -, confExistsMv⟩ := AbcNumberFields.E.varTop
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_ge.1
  have hpow : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast hok.card
  have hexp : Real.exp (-L.x) ≤ Real.exp (n * L.S.lP - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.prob.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hprob := hL.prob.2.2.1
  have hcard2 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have hN0 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.lP - L.x)).le
  have hsmall : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.lP - L.x) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := hprob
  have hfamπ : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.lP - L.x) ≤ L.π := by
    refine le_trans ?_ hprob
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have hJ : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold LiftScale.h; positivity
  have hε : 0 ≤ L.ε := by unfold LiftScale.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.lost.2.2.1
  obtain ⟨V, I, -, hV⟩ := freshExists (∅ : Finset Name) z₂
  have hVc : IsConfiguration₂ V z₂ 0 := jointLaw_close_zero_of_eq_prod_boxes hV
  obtain ⟨y, hy, hyrep⟩ := hlift V hVc
  have hbox := scaleBox V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : app (fun v α => v (.inl α) + u * v (.inr α)) V = app (pushMap u) V := rfl
  rw [happ] at hbox
  obtain ⟨g, hg⟩ := confExistsMv _ Z z _ 0 hbox hZ
  have hoff : Off (mvF g (app (pushMap u) V)) Z L.π := by
    unfold Off at hg ⊢
    linarith
  have hfam : L.S.Fam V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (boxFacts V z₂ L.x hVc).1 L.S hok.big P hP
    exact ⟨E, hatMono _ V E _ _ hE hfamπ⟩
  have hrep : L.S.IsRep V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (pairCountingLawsOf L.S).mono hyrep le_rfl fun P hP hq => ?_
    exact (representativeMoveLawsOf L.S P V _ a y _ _ hP hq).near y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.prob.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', hy'rep⟩ :=
    finish L hL V Z (pushMap u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep hfam (fun α => hVc.1 α) hoff (pulls_pushMap u w)
    (by have := hok.card; rw [Fintype.card_sum] at this; omega) hok.sum
  refine ⟨y', hy', (pairCountingLawsOf L.S).mono hy'rep ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (representativeMoveLawsOf L.S P Z _ a y' _ _ hP hq).near y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
