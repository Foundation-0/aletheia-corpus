module

public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.TermMaps
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TileLaws
open TileContexts
variable {V : Type} [Fintype V] [DecidableEq V] (φ : IntegralFunctional V)

section tensors
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem weightedValue_lowestDegree_le {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ) (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.letterWeightedValue S wt ≤ φ.letterWeightedValue T wt := by
  classical
  refine φ.weightedValue_le_of_laurent_degeneration (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (isLowest_iff.2 fun x => ?_) h0 fun x z _ h => ?_
  · have himg : polyImage (fun v a b => if a = b then Polynomial.X ^ d v a else 0) T x =
        Polynomial.X ^ (∑ v, d v (x v)) * Polynomial.C (T x) := by
      rw [polyImage, sum_eq_single x (fun z _ hz => ?_) (by simp)]
      · simp [prod_pow_eq_pow_sum]
      · obtain ⟨v, hv⟩ := Function.ne_iff.1 hz
        rw [prod_eq_zero (mem_univ v) (by simp [hv.symm]), zero_mul]
    rw [himg, hS]
    rcases eq_or_ne (T x) 0 with hx | hx
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
    refine ⟨Polynomial.X ^ k * Polynomial.C (T x), by rw [hk, pow_add, mul_assoc], ?_⟩
    rcases k with _ | k <;> simp [hk]
  · rw [show x = z from funext fun v => (ite_ne_right_iff.1 (h v)).1]

theorem weightedValue_le_of_parts {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ) (h0 : S ≠ 0)
    (h : ∀ n τ, part c S n τ ≠ 0 → part c' T n τ ≠ 0 ∧
      φ.val (part c S n τ) + typeWt β τ ≤ φ.val (part c' T n τ) + typeWt β' τ) :
    (φ.letterWeightedValue S fun v a => β v (c v a)) ≤ φ.letterWeightedValue T fun v a => β' v (c' v a) := by
  refine le_of_forall_log (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, htop⟩ := φ.exists_top c β h0 m
  rw [mul_one, mul_assoc]
  linarith [(h m τ hτ).2, φ.val_part_add_typeWt_le_weightedValue c' β' T m τ (h m τ hτ).1]

theorem val_pow_smul {a : ℚ} (ha : a ≠ 0) (h : ∀ T : (∀ v, X v) → ℚ, T ≠ 0 → φ.val (a • T) = φ.val T - 1)
    {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (k : ℕ) : φ.val (a ^ k • T) = φ.val T - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero k ha) h0), ih, Nat.cast_succ, sub_sub]

end tensors

section nets
variable {N N' : Net V} (o : V)

theorem val_add_const (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c :=
  le_antisymm (Net.val_le_add φ o h0 fun _ => le_rfl)
    (le_sub_iff_add_le.1 ((Net.val_le_add φ o h0 (c := -c) fun _ => by simp).trans_eq (sub_eq_add_neg _ _).symm))

section unit
variable {o} {M : Type} [Fintype M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

omit [Fintype V] [Fintype M] in
include ho in
theorem withUnit_inj (N : Net V) :
    Function.Injective fun (p : N.U × M) (v : V) => (N.l p.1 v, if v ∈ S then p.2 else m₀) := fun p q h =>
  Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))

def withUnit (N : Net V) : Net V where
  U := N.U × M
  X := N.X × M
  c p := N.c p.1
  l p v := (N.l p.1 v, if v ∈ S then p.2 else m₀)
  inj := withUnit_inj ho m₀ N

theorem val_withUnit (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) : (withUnit ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) := by
  classical
  refine Eq.trans ?_ ((Net.val_cat (b := fun _ => true) φ ho m₀ (fun _ _ => rfl) h0 w).trans
    (val_add_const φ o h0 w _))
  exact Net.val_eq (N := N.cat (fun _ => true) ho m₀) (N' := withUnit ho m₀ N) φ o (fun p => ⟨p, .inl rfl⟩)
    (fun p => ⟨p.1, rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl) (h0.elim fun u hu => ⟨(u, m₀), hu⟩) fun _ => rfl

end unit

open Classical in
theorem val_le_of_tables (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ} {w : N.X → ℝ}
    (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) : N'.val φ o w' ≤ N.val φ o w := by
  refine φ.weightedValue_mono_integer_table A (fun x => ?_) (Net.netTensor_ne_zero h0) fun x z hz hx => ?_
  · have h1 : tensorImage (fun v a b => (A v a b : ℚ)) N.netTensor x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [tensorImage, Net.netTensor, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    simp only [h1, ← Int.cast_prod, hA, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    split_ifs <;> simp [hc]
  · obtain ⟨u, rfl⟩ := Net.exists_pureTripleTensor hz
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero (hA u x ▸ prod_ne_zero_iff.2 fun v _ => hx v)
    obtain ⟨rfl, hk⟩ := ite_ne_right_iff.1 hu'
    simpa using hw u' u hk

end nets
end AbcFoundations.Tiling.TileLaws
