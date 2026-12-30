module

public import AbcConjecture.Foundations.Tiling.PlacedValues.BoundingSchemes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.PlacedValues
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : PFun P)

theorem add_le_weightedValue_product {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (toIntegralFunctional F y).letterWeightedValue S ws + (toIntegralFunctional F y).letterWeightedValue T wt ≤
      (toIntegralFunctional F y).letterWeightedValue (kr S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le_of_forall_mul_le_log
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (toIntegralFunctional F y).exists_top (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (toIntegralFunctional F y).exists_top (fun _ a => a) wt hT n
  have h3 := (toIntegralFunctional F y).val_add_le_mul_weightedValue (kronecker_ne_zero₂ hS hT) (fun v a => ws v a.1 + wt v a.2) (kronecker_ne_zero₂ hσ hτ)
    (fun v a => HasType a.1 (σ v) ∧ HasType a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [kr, part_eq, pw]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(part_support (left_ne_zero_of_mul hz)).1 v, (part_support (right_ne_zero_of_mul hz)).1 v⟩)
    (w := typeWt ws σ + typeWt wt τ) fun z hz => by
      rw [← part_weight (left_ne_zero_of_mul hz), ← part_weight (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [zfun_val_eq_val_at, F.mul _ _ y hσ hτ] at h3
  simp only [zfun_val_eq_val_at, zfun_G_eq_g] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem part_smul (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    part (fun _ a => a) (c • T) n τ = c ^ n • part (fun _ a => a) T n τ := by
  funext z
  simp only [part_eq, pw, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem weightedValue_le_weightedValue_smul {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (toIntegralFunctional F y).letterWeightedValue T wt ≤ (toIntegralFunctional F y).letterWeightedValue (c • T) wt := by
  refine (toIntegralFunctional F y).letterWeightedValue_le_of_parts hT wt fun n τ h => ?_
  have h1 := (toIntegralFunctional F y).val_part_add_typeWt_le_weightedValue (fun _ a => a) wt (c • T) n τ
    (by rw [part_smul]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [part_smul, zfun_val_eq_val_at, F.smul (pow_ne_zero n hc)] at h1

theorem exists_int_polys {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem weightedValue_le_of_rational_degeneration {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : IsDegen A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (toIntegralFunctional F y).letterWeightedValue S ws ≤ (toIntegralFunctional F y).letterWeightedValue T wt := by
  obtain ⟨q, B, hq, hB⟩ := exists_int_polys fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (weightedValue_le_weightedValue_smul F hc h0 y ws).trans ((toIntegralFunctional F y).weightedValue_le_of_laurent_degeneration (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v hv => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [hv]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem sum_push {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem le_weightedValue_push (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (toIntegralFunctional F (y ∘ h)).letterWeightedValue T wt ≤
    (toIntegralFunctional F y).letterWeightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (toIntegralFunctional F (y ∘ h)).letterWeightedValue_le_of_parts h0 wt fun n τ hτ => ?_
  rw [zfun_val_eq_val_at, ← F.push' h, ← zfun_val_eq_val_at]
  refine (toIntegralFunctional F y).val_add_le_mul_weightedValue (push_ne_zero h0 h) _ (push_ne_zero hτ h)
    (fun v' a => ∀ v, h v = v' → HasType (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, part_eq, pw]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (part_support hz).1 v
  · rw [← part_weight hz wt, ← sum_push h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v hv => ?_).le
    rw [(mem_filter.1 hv).2]

theorem weightedValue_push_le (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (toIntegralFunctional F y).letterWeightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (toIntegralFunctional F (y ∘ h)).letterWeightedValue T wt := by
  refine (toIntegralFunctional F y).letterWeightedValue_le_of_parts (push_ne_zero h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : Res (part (fun _ a => a) (push h T) n τ) (push h (cut T wt n c)) := by
    refine res_of_proj (fun v' a => HasType a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (part_support hz).1
    simp only [push, part_eq, cut, pw]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).sum_eq fun a => wt v (a v)]
  have hcut : cut T wt n c ≠ 0 := fun h1 => hres.ne_zero hτ (by rw [h1]; rfl)
  have h1 := (toIntegralFunctional F (y ∘ h)).val_cut_add_sum_le_mul_weightedValue h0 wt hcut
  have h2 := F.res hres y
  have h3 : typeWt (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [typeWt, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v hv => by simp only [hc, (mem_filter.1 hv).2]
  rw [F.push'] at h2
  simp only [zfun_val_eq_val_at] at h1 ⊢
  linarith

end push
end AbcFoundations.Tiling.PlacedValues
