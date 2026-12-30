module

public import AbcConjecture.Foundations.DiagonalArgument.Expansion

@[expose] public section

namespace AbcFoundations.Diagonal.Step
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

lemma exp_comp {D i u m : ℕ} {p : UseSizes} {X X' A : Type} [Fintype A] {f : X → WeightRing} {f' : X → A → WeightRing}
    {n : X → A → Bool → ℕ} (h : Exp D i p u m f f' n) (r : X' → X) :
    Exp D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma fits_mono {p : UseSizes} {h u u' σ : ℕ} (H : p.Fits h u σ) (e : u' ≤ u) : p.Fits h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_fun_eq (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def HeavyUsesBoundedBudget {It A : Type} [Fintype It] (n : A → Bool → ℕ) (σ : ℕ) (a : It → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma rw_two {Fr : Frame} {h i c u m m' σ : ℕ} {p : UseSizes} {Z Tf It X A₁ A₂ : Type} [Fintype Z] [Fintype Tf]
    [Fintype It] [Fintype A₁] [Fintype A₂] {f : X → WeightRing} {F₁ : X → A₁ → WeightRing} {G : X × A₁ → A₂ → WeightRing}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : Exp Fr.D i p u m f F₁ fun _ => n₁)
    (E₂ : Exp Fr.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : Fr.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card It * (m' + m + u * (p.m + 2)) + Fr.s ≤ h)
    (hp : p.Fits h (card It * u) σ) (ρ : Z × Tf × Tf → It → X) :
    RewritesAtCenter Fr h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : It → A₁, ∑ y₂ : It → A₂,
      ind (HeavyUsesBoundedBudget n₁ σ y₁ ∧ HeavyUsesBoundedBudget n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card It * m' + card It * m) + card It * u * (p.m + 2) + Fr.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have F1 : Fr.Flat i (i + 1) h := hF.sub le_rfl (by omega) (by omega)
  have F2 : Fr.Flat (i + 1) (i + 1 + 1) h := hF.sub (by omega) (by omega) le_rfl
  have R₁ := (Exp.prod fun t : It => exp_comp E₁ fun x => ρ x t).rw (h := h) (c := c) F1 (by omega) hp
  have hn : ∀ _ : Z × Tf × Tf, ∑ y₁ : It → A₁, nrm Fr.D (ind (HeavyUsesBoundedBudget n₁ σ y₁)) ≤ 2 ^ (card It * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => nrm_ind_le _).trans ?_
    rw [card_univ, card_fun_eq, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((Exp.prod fun t : It => exp_comp E₂ fun x : It → X × A₁ => x t).under
    (fun _ y₁ => ind (HeavyUsesBoundedBudget n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (IsSignOrZero.ind _).ep) hn).rw
    (h := h) (c := c) F2 hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, ind_mul, and_comm]
  rfl

end
end AbcFoundations.Diagonal.Step
