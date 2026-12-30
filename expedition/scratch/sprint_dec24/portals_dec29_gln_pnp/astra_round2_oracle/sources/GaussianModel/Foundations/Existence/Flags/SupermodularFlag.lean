import GaussianModel.Foundations.Existence.Flags.Basic
import GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
open Nullstellensatz.Shadow
open scoped ENNReal
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P : α → Prop} {θ θ' : α → ℝ} {a b a' b' c s η ε : ℝ} {A : α} {y C : Flag α} {H : α → ℝ≥0∞}

namespace Gain
variable (h : Gain P θ a b)
include h

theorem lawSupportedIn_of_maximiser (p : y.In P) (m : ∀ t A, P A → θ A - t * rk A ≤ θ (y t) - t * rk (y t)) : y.LawSupportedIn (Icc a b) :=
  lawSupportedIn_Icc_iff.2 ⟨tendsto_nhds_unique (y.tendsto_lt a) (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (k : t < a) => .symm <|
    eq_of_le_of_rk_le le_top <| le_of_mul_le_mul_left (by linear_combination m t _ h.lat.top + h.ge (p t)) (sub_pos.2 k))), fun t k => .symm <|
    eq_of_le_of_rk_le bot_le <| le_of_mul_le_mul_left (by linear_combination m t _ h.lat.bot + h.le (p t) - h.bot + b * rk_bot (α := α)) (sub_pos.2 k)⟩

theorem isShadow_of_max (p : y.In P) (m : ∀ t A, P A → θ A - t * rk A ≤ θ (y t) - t * rk (y t)) : IsShadow P θ y := by
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 (h.lawSupportedIn_of_maximiser p m)
  have le {Z} (z : P Z) : θ Z ≤ y.meanOn Z := by
    have := le_of_second_order (D := fun s => θ (y s ⊓ Z) - y.meanOn (y s ⊓ Z)) (r := fun s => rk (y s ⊓ Z)) (fun s t l => by
      have k := h.add_le (p t) (h.lat.inf (p s) z); have r := rk_sup_add_inf (y t) (y s ⊓ Z)
      rw [← inf_assoc, inf_eq_left.2 (y.antitone l)] at k r
      linear_combination k + m t _ (h.lat.sup (p t) (h.lat.inf (p s) z)) + t * r +
        le_meanOn_sub (y := y) (inf_le_inf_right Z (y.antitone l)) inf_le_left) (le_max_left a (b + 1))
    simpa [top, bot (max a (b + 1)) (by simp), h.bot] using this
  have eq t : θ (y t) = y.meanOn (y t) := (le (p t)).antisymm <| by
    have := le_of_second_order (D := fun s => y.meanOn (y s) - θ (y s)) (r := fun s => rk (y s)) (fun s t l => by
      linear_combination m s _ (p t) + meanOn_sub_le_mul (y := y) (s := t) (y.antitone l) fun _ k => inf_le_of_left_le (y.antitone k.le)) (le_max_left t (b + 1))
    simpa [bot (max t (b + 1)) (by simp), h.bot] using this
  exact ⟨p, le, eq, by simpa [top] using (eq a).symm⟩

theorem mul_exc_le_of_near_max (k : IsShadow P θ' y) (mono : ∀ A B, P A → P B → A ≤ B → θ B - θ A ≤ θ' B - θ' A) (p : P A)
    (near : ∀ B, P B → θ B - (s + η) * rk B ≤ θ A - (s + η) * rk A + ε) : η * exc A (y s) ≤ ε := by
  have q := k.mem s
  rw [excess_eq_rank_sub_rank_inf₂]
  linear_combination near _ (h.lat.inf p q) + k.max s (h.lat.sup p q) + h.add_le p q + mono _ _ q (h.lat.sup p q) le_sup_right + s * rk_sup_add_inf A (y s)

variable [CompleteSpace α]

theorem isShadow : IsShadow P θ (shadowOf P θ) := by
  let S : HarderNarasimhanLattice P rk θ := .ofRank (fun p q => ⟨h.lat.sup p q, h.lat.inf p q, h.add_le p q⟩)
    ⟨|b| * rk (⊤ : α), fun A p => (h.le p).trans (mul_le_mul (le_abs_self b) (rk_le_top A) (rk_nonneg _) (abs_nonneg _))⟩
  have := S.isComplete_of_closed h.closed
  have q : HarderNarasimhanLattice.Pair P ⊥ ⊤ := ⟨h.lat.bot, h.lat.top, bot_le⟩
  have k : Tame (S.step ⊥ ⊤) := .of_bounded (S.step_anti q) ((S.step_eq_right q).2 fun A p _ _ => h.ge p)
    (S.step_eq_left q (fun A p _ _ => by simpa [h.bot] using h.le p) (lt_add_one b))
  refine Classical.epsilon_spec ⟨ofSteps _ k fun t => (S.tendsto_step q t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self),
    h.isShadow_of_max (S.step_mem q) fun t A p => ?_⟩
  simp only [coe_ofSteps]; linear_combination S.le_h0 q p bot_le le_top (-t) + S.h0_step q t

theorem shadowOf_lawSupportedIn : (shadowOf P θ).LawSupportedIn (Icc a b) := h.lawSupportedIn_of_maximiser h.isShadow.mem fun t _ => h.isShadow.max t

theorem mono (k : IsShadow P θ' y) (mono : ∀ A B, P A → P B → A ≤ B → θ B - θ A ≤ θ' B - θ' A) : shadowOf P θ ≤ y :=
  le_of_lt_steps fun s t l => excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| nonpos_of_mul_nonpos_right
    (h.mul_exc_le_of_near_max (η := t - s) k mono (h.isShadow.mem t) fun B p => by simpa only [add_sub_cancel, add_zero] using h.isShadow.max t p) (sub_pos.2 l)

theorem map_eq {f : Map α α} (e : f.IsEmb) (onto : Function.Surjective f) (p : ∀ A, P (f A) ↔ P A) (k : ∀ A, θ (f A) = θ A) : (shadowOf P θ).map f = shadowOf P θ :=
  (h.isShadow.map e (onto.forall.2 fun A => ⟨fun m => ⟨A, (p A).1 m, rfl⟩, fun ⟨B, m, e⟩ => e ▸ (p B).2 m⟩) k).unique h.isShadow

end Gain

section
variable {L : Lin} [Sited L] [Complete L] {ι : Type} [Finite ι] {P : L.Sub ι → Prop} {θ : L.Sub ι → ℝ} (h : Gain P θ a b)
include h

theorem Gain.perm_eq {g} (p : ∀ A, P (perm g A) ↔ P A) (k : ∀ A, θ (perm g A) = θ A) : img (perm g) (shadowOf P θ) = shadowOf P θ :=
  h.map_eq (Map.isEmb_ofEmb _) (fun A => ⟨perm g⁻¹ A, by simp⟩) p k

theorem Gain.on {S : Set Site} (c : S.Countable) (k : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → ∀ A, (P (perm g A) ↔ P A) ∧ θ (perm g A) = θ A) (t) :
    On S (shadowOf P θ t) := (on_iff c).2 fun g f => congrArg (· t) (h.perm_eq (fun A => (k g f A).1) fun A => (k g f A).2)

end

namespace IsHeight
variable (h : IsHeight H)
include h

omit [RankLattice α] h in
theorem finite_of (l : ∀ A B, H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B) {A B} (p : H A ≠ ⊤) (q : H B ≠ ⊤) : H (A ⊔ B) ≠ ⊤ ∧ H (A ⊓ B) ≠ ⊤ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (by finiteness) (l A B))

theorem isLat : IsLat (H · ≠ ⊤) := ⟨by simp [h.bot], by simp [h.top], fun p q => (finite_of h.add_le p q).2, fun p q => (finite_of h.add_le p q).1⟩

theorem gain (k : C.LawSupportedIn (Icc a b)) (pos : 0 < c) : Gain (H · ≠ ⊤) (fun A => C.meanOn A - c * (H A).toReal) a b := by
  have m := Nullstellensatz.supermodular_meanOn k
  have n A : 0 ≤ c * (H A).toReal := by positivity
  refine ⟨h.isLat, by simp [h.bot], fun {A B} p q => ?_, fun v => ?_, fun {A} _ => ?_, fun {A} _ => ?_⟩
  · have := ENNReal.toReal_le_add (h.add_le A B) p q
    rw [ENNReal.toReal_add (h.isLat.sup p q) (h.isLat.inf p q)] at this; linear_combination c * this + m.add_le A B
  · have e : Continuous fun A => ENNReal.ofReal ((C.meanOn A - v) / c) := ENNReal.continuous_ofReal.comp (by fun_prop)
    convert (isClosed_le (continuous_const (y := v)) C.continuous_meanOn).inter (h.lower.isClosed_epigraph.preimage (continuous_id.prodMk e)) using 1
    ext A; have := n A
    by_cases p : H A = ⊤; · simp [p]
    by_cases l : v ≤ C.meanOn A
    · simp [p, l, ENNReal.le_ofReal_iff_toReal_le p (div_nonneg (sub_nonneg.2 l) pos.le), le_div_iff₀' pos, le_sub_comm]
    · exact iff_of_false (fun x => l (by linarith [x.2])) fun x => l x.1
  · have := m.le (bot_le (a := A)); simp only [meanOn_bot, rk_bot] at this; linarith [n A]
  · simp only [h.top, ENNReal.toReal_zero]; linarith [m.ge (le_top (a := A)), n A]

end IsHeight

end GaussianFoundations.Existence.Flags
