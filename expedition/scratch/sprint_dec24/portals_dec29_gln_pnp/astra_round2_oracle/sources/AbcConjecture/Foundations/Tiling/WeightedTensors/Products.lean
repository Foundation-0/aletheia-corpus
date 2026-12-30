module

public import AbcConjecture.Foundations.Tiling.WeightedTensors.Monotonicity
public import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.WeightedValue
open WeightedPlacedTensor
open Flat (V1)
variable (F : Flat) {a b : WeightedPlacedTensor}

theorem g_eq_V1 {V : Type} [Fintype V] [DecidableEq V] (y : V → E2) : F.g y = V1 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [PFun.g, F.onePlace _ _ fun u => hV.elim u, zero_div, ← V1_const (V := V) 0]
    exact congrArg V1 (Subsingleton.elim ..)
  · exact F.g_eq_V1 y

theorem value_eq_w0_of_isEmpty (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.rv F = a.w0 := by
  rw [rv, show a.wt = 0 from Subsingleton.elim .., IntegralFunctional.letterWeightedValue_zero _ ha, zfun_val_eq_val_at,
    F.onePlace _ _ fun u => hV.elim u, zero_add]

theorem mul_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem weightedValue_mul₂ (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).rv F = a.rv F + b.rv F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → E2 := Sum.elim a.y b.y
  have h1 := weightedValue_product_eq_add F.toPFun y (push_ne_zero ha Sum.inl) (push_ne_zero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [weightedValue_push_eq _ _ ha, weightedValue_push_eq _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).finX
  have h2 : (toIntegralFunctional F.toPFun y).letterWeightedValue (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (toIntegralFunctional F.toPFun a.y).letterWeightedValue a.T a.wt + (toIntegralFunctional F.toPFun b.y).letterWeightedValue b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (toIntegralFunctional F.toPFun y).weightedValue_comap_le (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (mul_ne_zero ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (toIntegralFunctional F.toPFun y).weightedValue_comap_le (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (kronecker_ne_zero₂ (push_ne_zero ha _) (push_ne_zero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (toIntegralFunctional F.toPFun y).letterWeightedValue (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.w0 + b.w0) = _
  rw [h2, rv, rv]
  ring

open Classical in
@[reducible] def pi {M : Type} [Fintype M] (Y : M → WeightedPlacedTensor) : WeightedPlacedTensor where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  w0 := ∑ m, (Y m).w0

theorem tot_pi {M : Type} [Fintype M] (Y : M → WeightedPlacedTensor) (z : ∀ p, (pi Y).X p) :
    (pi Y).tot z = ∑ m, (Y m).tot fun l => z ⟨m, l⟩ := by
  have : (pi Y).tot z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).w0 := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem pi_ne_zero {M : Type} [Fintype M] {Y : M → WeightedPlacedTensor} (h : ∀ m, (Y m).T ≠ 0) : (pi Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem step_pi_equiv {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → WeightedPlacedTensor) :
    (pi Y).Step (pi fun m => Y (e m)) :=
  Step.of_cases (a := pi Y) (b := pi fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [tot_pi, tot_pi]
      exact (e.sum_comp fun m => (Y m).tot fun l => z ⟨m, l⟩).ge

theorem value_pi_of_isEmpty {M : Type} [Fintype M] [IsEmpty M] (Y : M → WeightedPlacedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (pi Y).rv F = ∑ m, (Y m).rv F := by
  rw [value_eq_w0_of_isEmpty F (a := pi Y) ⟨fun p => isEmptyElim p.1⟩ (pi_ne_zero h)]
  simp

theorem value_pi_option {M : Type} [Fintype M] (Y : Option M → WeightedPlacedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (pi Y).rv F = ((Y none).mul (pi fun m => Y (some m))).rv F := by
  refine le_antisymm (Step.rv_le_of_step F ?_ (pi_ne_zero h)) (Step.rv_le_of_step F ?_ (mul_ne_zero (h _) (pi_ne_zero fun _ => h _)))
  · refine Step.of_cases (a := pi Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((tot_pi Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (tot_mul ..).trans (congrArg _ (tot_pi ..))).le
  · refine Step.of_cases (b := pi Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((tot_pi ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (tot_mul ..).trans (congrArg _ (tot_pi ..))).ge

theorem value_pi_eq_sum {M : Type} [Fintype M] (Y : M → WeightedPlacedTensor) (h : ∀ m, (Y m).T ≠ 0) : (pi Y).rv F = ∑ m, (Y m).rv F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → WeightedPlacedTensor, (∀ m, (Y m).T ≠ 0) → (pi Y).rv F = ∑ m, (Y m).rv F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (Step.rv_le_of_step F (step_pi_equiv e Y) (pi_ne_zero h)) ?_
    have := Step.rv_le_of_step F (step_pi_equiv e.symm fun m => Y (e m)) (pi_ne_zero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact value_pi_of_isEmpty F Y h
  · rw [value_pi_option F Y h, weightedValue_mul₂ F (h _) (pi_ne_zero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : WeightedPlacedTensor) (n : ℕ) : WeightedPlacedTensor where
  V := a.V
  X v := Fin n → a.X v
  T := pw n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  w0 := n * a.w0

theorem value_pow_eq_mul (ha : a.T ≠ 0) (n : ℕ) : (pow a n).rv F = n * a.rv F := by
  rw [rv, rv, mul_add, ← IntegralFunctional.letterWeightedValue_power _ ha]

theorem tot_pow (a : WeightedPlacedTensor) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).tot z = ∑ i, a.tot fun v => z v i := by
  have : (pow a n).tot z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.w0 := rfl
  rw [this, sum_comm]
  simp [tot, sum_add_distrib]

open Classical in
@[reducible] def lab (a : WeightedPlacedTensor) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : WeightedPlacedTensor :=
  { pow a n with T := fun z => if cnt c (z u) = k then pw n a.T z else 0 }

theorem value_le_of_labelPart_le (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (lab a u c n k).T ≠ 0 → (lab a u c n k).rv F ≤ n * s) : a.rv F ≤ s := by
  classical
  rw [rv, ← le_sub_iff_add_le]
  refine IntegralFunctional.letterWeightedValue_le_of_forall_parts _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, cnt (fun a => a) (z v) = τ v) :
      part (fun _ a => a) a.T n τ z = (lab a u c n (cnt c (z₀ u))).T z :=
    (part_of_type _ _ hz).trans
      (ite_eq_left (cnt_eq_of_cnt_id c ((hz u).trans (type_of_part_ne_zero hz₀ u).symm))).symm
  have h0 : (lab a u c n (cnt c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (type_of_part_ne_zero hz₀) ▸ hz₀⟩
  have h1 := (toIntegralFunctional F.toPFun a.y).val_add_le_weightedValue_of_projection (n := 1) (T := (lab a u c n (cnt c (z₀ u))).T)
    (wt := (pow a n).wt) (w := typeWt a.wt τ) (fun _ x _ => x) (fun v x => cnt (fun a => a) x = τ v)
    (fun z hz => by simp [pw, hT z hz]) (fun _ => part_of_not_type _ _)
    (fun z hz => by simp [typeWt_eq a.wt hz]) hp
  have h2 : (toIntegralFunctional F.toPFun a.y).letterWeightedValue (lab a u c n (cnt c (z₀ u))).T (pow a n).wt + n * a.w0 ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end AbcFoundations.Tiling.WeightedValue
