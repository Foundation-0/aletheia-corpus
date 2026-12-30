module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings
import AbcConjecture.Foundations.HadamardValuedLattices.HarderNarasimhanExistence.Existence
import AbcConjecture.Foundations.HadamardValuedLattices.HarderNarasimhanExistence.Defect
import AbcConjecture.Foundations.HadamardValuedLattices.ProjectionLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.HadamardProducts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
open HCone
def IsHarderNarasimhan (deg : L → EReal) (h : Fil L) : Prop :=
  (∀ S, deg S ≤ (ip (ind S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (ip (ind (h.step a)) h : ℝ)
structure IsDeg (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  usc : @UpperSemicontinuous L _ (ValLat.metric (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem IsDeg.exists_dom {deg : L → EReal} (hd : IsDeg deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem IsDeg.le_of_near {deg : L → EReal} (hd : IsDeg deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, ValLat.d1 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := ValLat.metric (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.1 (hd.usc T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (near (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem IsDeg.exists_isHarderNarasimhan {deg : L → EReal} (hd : IsDeg deg) (B : ℝ) (hB : ∀ x : Fil L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → choquet (fun S => (deg S).toReal) x ≤ B * nrm x) :
    ∃ h : Fil L, IsHarderNarasimhan deg h ∧ nrm h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.exists_dom
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : Fil L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      choquet (fun S => (deg S).toReal) x ≤ B * nrm x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : HNExistence.IsRealDegreeFunction P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c near => ?_, |B| * √(mass L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.le_of_near fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := near ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (HNExistence.le_sqrt_of_choquet h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (val_le_mass S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.exists_fil hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem exists_isHarderNarasimhan₂ (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (usc : @UpperSemicontinuous L _ (ValLat.metric (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Fil L), Antitone S →
      (∀ z, ip z x = ∑ i, w i * ip z (ind (S i)) - c * z.mean) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * nrm x : ℝ)) :
    ∃ h : Fil L, IsHarderNarasimhan deg h := by
  refine (IsDeg.exists_isHarderNarasimhan ⟨h0, h1, hT, sup, usc⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := exists_chain_of_finite fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      choquet f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [HNExistence.choquet_chain hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [coneInner_comm, inner_eq_choquet₂, sum _ (HNExistence.product_ind_bot_left z), inner_ind_top₂]
    simp only [coneInner_comm z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← coe_sum, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def defect (deg : L → EReal) (h x : Fil L) : ℝ≥0∞ :=
  ∫⁻ a, (((ip (ind (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg deg' : L → EReal} {h h' : Fil L}
theorem IsHarderNarasimhan.mean_eq (H : IsHarderNarasimhan deg h)
    (usc : @UpperSemicontinuous L _ (ValLat.metric (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.mean : ℝ) := by
  let _ := ValLat.metric (L := L)
  refine le_antisymm (inner_ind_top₂ h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => ValLat.d1 (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [ValLat.d1_of_le le_top, mass, sub_self] using (tendsto_val_step h).const_sub (mass L)
  have lim : Tendsto (fun n : ℕ => ip (ind (h.step (-n))) h) atTop (𝓝 h.mean) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => inner_ind_top₂ h ▸ abs_inner_ind_sub_le (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (nrm h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (usc ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem toENNReal_sub_le {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem IsHarderNarasimhan.isEps (hd : IsDeg deg) (H : IsHarderNarasimhan deg h) :
    HNExistence.IsEps fun S => (((ip (ind S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [HNExistence.product_ind_bot_left, hd.bot], by simp [H.mean_eq hd.usc, inner_ind_top₂], ?_⟩
  let _ := ValLat.metric (L := L)
  have cont : Continuous fun S : L => ip (ind S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => abs_inner_ind_sub_le S T h) ?_)
    have lim : Tendsto (fun S => ValLat.d1 S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (nrm h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.usc).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using toENNReal_sub_le r.coe_nonneg
theorem IsHarderNarasimhan.lowerSemicontinuous_defect (hd : IsDeg deg) (H : IsHarderNarasimhan deg h) : LowerSemicontinuous (defect deg h) :=
  (H.isEps hd).lowerSemicontinuous_total
theorem IsHarderNarasimhan.exists_finite_defect (hd : IsDeg deg) (H : IsHarderNarasimhan deg h) (x : Fil L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fil L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ defect deg h y ≤ defect deg h x := (H.isEps hd).exists_finite x hε
end Fil

end AbcFoundations
