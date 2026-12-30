module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InductiveStep.TwoExpansions

@[expose] public section

namespace AbcFoundations.Diagonal.Step
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

lemma vanishing_terms_cut {It Λ A Nm : Type} [Fintype It] [Fintype A] [Fintype Nm] {sd : Λ → Bool} (G : (Λ → F) → A → WeightRing)
    (nm : (Λ → F) → A → Nm → F) (b : (Nm → F) → ℝ)
    (hb : ∀ ν, Cut sd (b ν) fun z => ∑ a, ind (nm z a = ν) * G z a) (P : (It → Λ → F) → (It → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    Cut (fun p : It × Λ => sd p.2) (B + (card It * card Nm : ℕ)) fun z =>
      ∑ a : It → A, ind (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let Dead : (It → Nm → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, Cut (fun p : It × Λ => sd p.2) B fun z => ind (Dead ν) *
      ∏ t, ∑ a, ind (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : Dead ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((Cut.prod fun t => (hb (ν t)).cut_reindex (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [ind_pos hν, one_mul]
      simpa only [e] using hB z a p g
    · exact Cut.zero.congr fun _ => by rw [ind_neg hν, zero_mul]
  refine (Cut.terms (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_pi_prod, mul_sum, prod_mul_distrib, prod_ind, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (ind (Dead _)), sum_ind]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (ind_congr ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def emb (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def inst (x : Bits T → Q × Λ ⊕ Bool × Q × S → F) (t : Bits T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (emb t.2 v)

lemma width_of_cut [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((Bits T × Q) × (Λ ⊕ Bool × S) → F) → WeightRing} (c : Bool)
    (H : Cut (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    FactorsThroughWidthLe (card (Bits T → Q × S → F) / 2 ^ Δ) (fun (q : (Bits T → Q × Λ → F) × (Bits T → Q × S → F)) b =>
      Φ fun p => inst (join q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((FactorsThroughWidthLe.comp H (fun q p => inst (join q.1 q.2 q.2) p.1 p.2) fun b p => inst (join 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_fun_eq, card_fun_eq]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma rw_drop [Fintype Q] [Fintype Λ] [Fintype S] {A Nm : Type} [Fintype A] [Fintype Nm] {Fr : Frame}
    {h i c m m' : ℕ} (hF : Fr.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → WeightRing)
    (nm : (Λ ⊕ Bool × S → F) → A → Nm → F) (b : (Nm → F) → Bool → ℝ)
    (hG : ∀ z a, VariablesInRange 0 i (G z a) ∧ nrm Fr.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (Bits T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, Cut (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, ind (nm z a = ν) * G z a)
    (Bd Gd : (Bits T × Q → Λ ⊕ Bool × S → F) → (Bits T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (Bd z a → Bd z' a') ∧ (Gd z' a' → Gd z a))
    (hB : ∀ z a, Bd z a → ¬ Gd z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - Fr.Δ - (card (Bits T × Q) * card Nm : ℕ))) :
    RewritesAtCenter Fr h i 1 c
      (fun z a a' => ∑ y, ind (Bd (inst (join z a a')) y) * ∏ t, G (inst (join z a a') t) (y t))
      fun z a a' => ∑ y, ind (Bd (inst (join z a a')) y ∧ Gd (inst (join z a a')) y) *
        ∏ t, G (inst (join z a a') t) (y t) := by
  let sd : (Bits T × Q → Λ ⊕ Bool × S → F) → (Bits T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => Bd z a ∧ ¬ Gd z a ∧ sd z a = c
  have cut := fun c => width_of_cut (Δ := Fr.Δ) c (vanishing_terms_cut G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - Fr.Δ - (card (Bits T × Q) * card Nm : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have ep : ∀ (R : (Bits T × Q → A) → Prop) (z : Bits T × Q → _), VariablesInRange 0 i (∑ y, ind (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => VariablesInRange.sum fun _ _ => (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun _ _ => (hG _ _).1)
  have nr : ∀ (R : (Bits T × Q → A) → Prop) (z : Bits T × Q → _),
      nrm Fr.D (∑ y, ind (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (Bits T × Q) * (m' + m)) := fun R z => by
    refine (nrm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (Bits T × Q)) fun y _ => ?_).trans ?_)
    · refine nrm_mul_le.trans ((mul_le_of_le_one_left (nrm_nonneg _ _) (nrm_ind_le _)).trans ?_)
      refine (nrm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => nrm_nonneg _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_fun_eq, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine RewritesAtCenter.drop (Dl := fun z a a' => ∑ y, ind (P false (inst (join z a a')) y) * ∏ t, G (inst (join z a a') t) (y t))
    (Dr := fun z a a' => ∑ y, ind (P true (inst (join z a a')) y) * ∏ t, G (inst (join z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨ep _ _, ep _ _, ep _ _⟩) (fun _ _ _ => ⟨nr _ _, nr _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize inst (join z a a') = x
  by_cases h1 : Bd x y <;> by_cases h2 : Gd x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end AbcFoundations.Diagonal.Step
