module

public import AbcConjecture.Foundations.Tiling.PlacedValues.Defs
import AbcConjecture.Foundations.Tiling.PlacedValues.Maps
import AbcConjecture.Foundations.Tiling.PlacedValues.LabelTransfer
import AbcConjecture.Foundations.Tiling.PlacedValues.ChainRule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open PlacedValues
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section pfun
variable (F : PFun P)

theorem weightedValue_product_eq_add {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (toIntegralFunctional F y).letterWeightedValue (kr S T) (fun v a => ws v a.1 + wt v a.2) =
      (toIntegralFunctional F y).letterWeightedValue S ws + (toIntegralFunctional F y).letterWeightedValue T wt :=
  le_antisymm ((toIntegralFunctional F y).weightedValue_product_le_add hS hT ws wt) (add_le_weightedValue_product F y hS hT ws wt)

theorem weightedValue_mono_rational_degeneration {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : IsDegen A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (toIntegralFunctional F y).letterWeightedValue S ws ≤ (toIntegralFunctional F y).letterWeightedValue T wt := PlacedValues.weightedValue_le_of_rational_degeneration F y A e h h0 hw

theorem weightedValue_labelSum_chain_rule {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((toIntegralFunctional F y).letterWeightedValue (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (toIntegralFunctional F y).letterWeightedValue (labelSum S m₀ T) wt := PlacedValues.weightedValue_chain_rule_exp F y hT hg wt

theorem weightedValue_push_eq {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (toIntegralFunctional F y).letterWeightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (toIntegralFunctional F (y ∘ h)).letterWeightedValue T wt :=
  le_antisymm (weightedValue_push_le F h h0 y wt) (le_weightedValue_push F h h0 y wt)

theorem weightedValue_update_le {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (toIntegralFunctional F (Function.update y v q)).letterWeightedValue T wt ≤
      (toIntegralFunctional F y).letterWeightedValue T wt + Real.log A.card * F.d (y v) q := by
  refine IntegralFunctional.letterWeightedValue_le_of_parts _ h0 wt fun n τ hτ => ?_
  have h1 := (toIntegralFunctional F y).val_part_add_typeWt_le_weightedValue (fun _ a => a) wt T n τ hτ
  have h2 := F.move (part (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((part_support hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [zfun_val_eq_val_at] at h1 ⊢
  linarith

theorem weightedValue_insert_label_le {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (toIntegralFunctional F y).letterWeightedValue (toldAt S q c T) (fun v a => wt v a.1) ≤ (toIntegralFunctional F y).letterWeightedValue T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  PlacedValues.weightedValue_label_transfer_le F h0 y wt hS hc q

end pfun

section flat
variable (F : Flat)

theorem convexOn_weightedValue_places_weights {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → E2) × (∀ v, X v → ℝ) => (toIntegralFunctional F.toPFun p.1).letterWeightedValue T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => IntegralFunctional.letterWeightedValue_le_of_parts _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((toIntegralFunctional F.toPFun p.1).val_part_add_typeWt_le_weightedValue (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((toIntegralFunctional F.toPFun q.1).val_part_add_typeWt_le_weightedValue (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.convexOn (part (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : typeWt (a • p + b • q).2 τ = a * typeWt p.2 τ + b * typeWt q.2 τ := by
    simp [typeWt, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [zfun_val_eq_val_at, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem weightedValue_translate {T : (∀ v, X v) → ℚ} (y : V → E2) (wt : ∀ v, X v → ℝ) (c : E2) :
    (toIntegralFunctional F.toPFun fun v => y v + c).letterWeightedValue T wt = (toIntegralFunctional F.toPFun y).letterWeightedValue T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (at' R fun v => y v + c) = F.val (at' R y) :=
    F.translate (at' R y) c
  simp only [IntegralFunctional.letterWeightedValue, zfun_val_eq_val_at, h]

theorem weightedValue_homogeneous (hF : F.Homog) {T : (∀ v, X v) → ℚ} (y : V → E2) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (toIntegralFunctional F.toPFun fun v => t • y v).letterWeightedValue T (fun v a => t * wt v a) = t * (toIntegralFunctional F.toPFun y).letterWeightedValue T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (at' R fun v => t • y v) + typeWt (fun v a => t * wt v a) τ) / n =
        t * ((F.val (at' R y) + typeWt wt τ) / n) := by
    have h1 : F.val (at' R fun v => t • y v) = t * F.val (at' R y) := hF (at' R y) t ht
    have h2 : typeWt (fun v a => t * wt v a) τ = t * typeWt wt τ := by simp only [typeWt, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [IntegralFunctional.letterWeightedValue, zfun_val_eq_val_at, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end AbcFoundations.Tiling
