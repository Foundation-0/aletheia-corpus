module

public import AbcConjecture.Foundations.Tiling.WeightedValues.Parts
public import AbcConjecture.Foundations.Tiling.WeightedValues.Degenerations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem le_of_forall_log {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace IntegralFunctional
variable (φ : IntegralFunctional V)

theorem val_power_zero (T : (∀ v, X v) → ℚ) : φ.val (pw 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : pw 0 U ≠ 0 := fun h => by
    simpa [pw] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (pw 0 U) ≤ φ.val (pw 0 W) :=
    φ.mono (zres_of_projection_substitution (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [pw]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem val_part_le {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : part c T n τ ≠ 0) : φ.val (part c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (zres_part_power c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [val_power_zero]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact power_ne_zero_of_part_ne_zero hz (by simp [pw])

def PartBound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, part (fun _ a => a) T n τ ≠ 0 →
    φ.val (part (fun _ a => a) T n τ) + typeWt wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem PartBound.le_log (h : φ.PartBound T wt s C)
    (hR : IsWeightMonotoneDegeneration R (fun _ => w) (pw n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ typeWt wt fun v a => τ v a then part (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then pw n T z else 0 := by
    rw [sum_types_apply (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, cnt (fun a => a) (z v) = fun a => (typeOf (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, typeWt_eq (c := fun _ a => a) wt hz, ite_apply, part_of_type _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, part_of_not_type _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.cut (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.ne_zero h0)
  · rw [log_card_types] at h1
    have h2 := φ.degen hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem PartBound.le (h : φ.PartBound T wt s C)
    (hR : IsWeightMonotoneDegeneration R (fun _ => w) (pw n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine le_of_forall_log (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : IsWeightMonotoneDegeneration (pw m R) (fun _ => m * w) (pw (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : IsWeightMonotoneDegeneration (pw m R) (fun _ => m * w) (pw m (pw n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.pw m
    refine hp.rename (fun v => (flatten (X v) m n).symm) (fun z => by rw [← power_mul_flatten]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← sum_flatten]; simp).le
  have := h.le_log hm (tensorPow_ne_zero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem bddAbove_normalized_part_values (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ part (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (part (fun _ a => a) T n τ) + typeWt wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, typeWt_eq wt (type_of_part_ne_zero hz), mul_sum]
  refine add_le_add (φ.val_part_le h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem partBound_weightedValue (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.PartBound T wt (φ.letterWeightedValue T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [typeWt_eq wt (type_of_part_ne_zero hz)] using φ.val_part_le h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.bddAbove_normalized_part_values T wt) ⟨n, τ, hn, h, rfl⟩)

theorem val_add_le_weightedValue_of_degeneration (hR : IsWeightMonotoneDegeneration R (fun _ => w) (pw n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.letterWeightedValue T wt := (φ.partBound_weightedValue T wt).le hR h0

theorem val_add_le_weightedValue_of_projection (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = pw n T fun v => f v (x v)) (hR0 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.letterWeightedValue T wt :=
  φ.val_add_le_weightedValue_of_degeneration ((IsWeightMonotoneDegeneration.refl _ _).comap f p hR hR0 hw) h0

theorem letterWeightedValue_le_of_forall_parts (h0 : T ≠ 0) (h : ∀ n τ, part (fun _ a => a) T n τ ≠ 0 →
    φ.val (part (fun _ a => a) T n τ) + typeWt wt τ ≤ n * s) : φ.letterWeightedValue T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (tensorPow_ne_zero h0 1)
    refine ⟨_, 1, fun v => cnt (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← part_of_type (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.AbcFoundations.Tiling.IsWeightMonotoneDegeneration.part {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {wu : (∀ v, Y v) → ℝ} (h : IsWeightMonotoneDegeneration (pw n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U wu) :
    IsWeightMonotoneDegeneration (part c T n τ) (fun _ => typeWt β τ) U wu :=
  h.comap (fun _ a => a) (fun v a => cnt (c v) a = τ v) (fun _ => part_of_type c T)
    (fun _ => part_of_not_type c T) fun _ hx => (typeWt_eq β hx).le

theorem PartBound.letterWeightedValue_le_of_partBound {φ : IntegralFunctional V} (h : φ.PartBound T wt s C) (h0 : T ≠ 0) : φ.letterWeightedValue T wt ≤ s :=
  φ.letterWeightedValue_le_of_forall_parts h0 fun _ _ hp => h.le ((IsWeightMonotoneDegeneration.refl _ _).part (fun _ a => a) wt) hp

end IntegralFunctional
end AbcFoundations.Tiling
