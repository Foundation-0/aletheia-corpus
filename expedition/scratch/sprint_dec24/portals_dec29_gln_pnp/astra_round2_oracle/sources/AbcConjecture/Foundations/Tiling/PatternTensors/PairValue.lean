module

public import AbcConjecture.Foundations.Tiling.PatternTensors.Ends

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PatternTensors
open Flat (V1)

variable (F : Flat) {q : ℕ}

abbrev Regs (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_regs_eq_sum_log {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (Regs n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def generalFrameEnd (n : Fin q → ℕ) (p₀ : E2) (p : Fin q → E2) (c : ℝ) : End (Regs n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  finX := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  w0 := c

variable {n : Fin q → ℕ}

def generalEndPattern (p₀ : E2) (p : Fin q → E2) (c : ℝ) (ω : Regs n) : ∀ l, (generalFrameEnd n p₀ p c).X l := Option.rec ω ω

theorem isEndPattern_generalFrameEnd (p₀ : E2) (p : Fin q → E2) (c : ℝ) : IsEndPattern (generalFrameEnd n p₀ p c) (generalEndPattern p₀ p c) := by
  refine isEndPattern_of (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun hne => hz (ite_eq_right hne)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem tot_generalFrameEnd (p₀ : E2) (p : Fin q → E2) (c : ℝ) (x) : (generalFrameEnd n p₀ p c).tot x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def units (n : Fin q → ℕ) (y : Fin q → U → E2) : WeightedPlacedTensor where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : Regs n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  w0 := 0

theorem isPatternTensor_units (y : Fin q → U → E2) :
    IsPatternTensor (units n y) (fun _ : Regs n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem tot_units (y : Fin q → U → E2) (x) : (units n y).tot x = 0 := (add_zero _).trans sum_const_zero

theorem ex_unit [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → E2) (G : ℝ) :
    (WeightedPlacedTensor.unit M y).ex F G = Real.exp (V1 y * Real.log (Fintype.card M) / G) := by
  have hT : (WeightedPlacedTensor.unit M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [WeightedPlacedTensor.ex, ite_eq_right hT, WeightedPlacedTensor.value_unit_eq_V1_mul_log_card]

theorem ex_units_zero (n : Fin 0 → ℕ) (y : Fin 0 → U → E2) {G : ℝ} (hG : 0 < G) : (units n y).ex F G = 1 := by
  have h := (isPatternTensor_unit Unit fun _ : Unit => (0 : E2)).reindex (Equiv.ofUnique (Regs n) Unit)
  have htot : ∀ x, (WeightedPlacedTensor.unit Unit fun _ : Unit => (0 : E2)).tot x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (isPatternTensor_units y).img h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((tot_units y _).trans (htot _).symm).le
  have h2 := h.img (isPatternTensor_units y) (fun _ _ _ _ => rfl) fun _ => ((tot_units y _).trans (htot _).symm).ge
  rw [le_antisymm (h1.ex_le F hG) (h2.ex_le F hG), ex_unit]
  simp

theorem ex_units_succ [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → E2) {G : ℝ} (hG : 0 < G) :
    (units n y).ex F G = (WeightedPlacedTensor.unit (Fin (n 0)) (y 0)).ex F G * (units (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((isPatternTensor_unit (Fin (n 0)) (y 0)).mul (isPatternTensor_units (n := Fin.tail n) (Fin.tail y))).reindex
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × Regs (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have htot : ∀ x, ((WeightedPlacedTensor.unit (Fin (n 0)) (y 0)).mul (units (Fin.tail n) (Fin.tail y))).tot x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (isPatternTensor_units y).img h ?_ fun _ => ((tot_units y _).trans (htot _).symm).le
  have h2 := h.img (isPatternTensor_units y) ?_ fun _ => ((tot_units y _).trans (htot _).symm).ge
  · rw [le_antisymm (h1.ex_le F hG) (h2.ex_le F hG), WeightedPlacedTensor.ex_mul]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem ex_units [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → E2) {G : ℝ} (hG : 0 < G) :
    (units n y).ex F G = Real.exp ((∑ r, V1 (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [ex_units_zero F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [ex_units_succ F n y hG, ex_unit, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem ex_pair_generalFrameEnd (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : E2) (p p' : Fin q → E2) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (pair s (generalFrameEnd n p₀' p' c') (generalFrameEnd n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (V1 ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → E2 := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := isPatternTensor_pair s (isEndPattern_generalFrameEnd (n := n) p₀' p' c') (isEndPattern_generalFrameEnd p₀ p c)
  have hu := (isPatternTensor_units (n := n) y).up (c' + c - s * Real.log (Fintype.card (Regs n)))
  have htot : ∀ ω x, (pair s (generalFrameEnd n p₀' p' c') (generalFrameEnd n p₀ p c)).tot (pairPattern s (generalEndPattern p₀' p' c') (generalEndPattern p₀ p c) ω) =
      ((units n y).up (c' + c - s * Real.log (Fintype.card (Regs n)))).tot x := fun ω x => by
    rw [tot_pair, tot_generalFrameEnd, tot_generalFrameEnd]
    exact (((tot_up _ _ x).trans (congrArg (· + _) (tot_units y x))).trans (zero_add _)).symm
  have h1 := hp.img hu ?_ fun _ => (htot _ _).le
  have h2 := hu.img hp ?_ fun _ => (htot _ _).ge
  · rw [le_antisymm (h1.ex_le F hG) (h2.ex_le F hG), WeightedPlacedTensor.ex_up, ex_units F hn y hG, ← Real.exp_add, ← add_div,
      log_card_regs_eq_sum_log hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem ex_pencil_generalFrameEnd_convex {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : E2)
    (p p' : ι → Fin q → E2) (c c' : ι → ℝ) (t t' : κ → Fin q → E2) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (pencil s (fun k => generalFrameEnd n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => generalFrameEnd n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (pencil s (fun k => generalFrameEnd n p₀ (t k) (d k)) (fun i => generalFrameEnd n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (pencil s (fun k => generalFrameEnd n p₀ (t' k) (d' k)) (fun i => generalFrameEnd n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := pencil s (fun k => generalFrameEnd n p₀ (t k) (d k)) (fun i => generalFrameEnd n p₀ (p i) (c i)) m
  let P' := pencil s (fun k => generalFrameEnd n p₀ (t' k) (d' k)) (fun i => generalFrameEnd n p₀ (p' i) (c' i)) m
  let Pθ := pencil s (fun k => generalFrameEnd n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => generalFrameEnd n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → E2 := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have hmix : ∀ x : E2, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : Pθ.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact hmix _
    · exact hmix _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact hmix _
    · exact hmix _
    · rfl
  have hzero : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : Pθ.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, hzero x, rfl, hzero x]
  have h0 : Pθ.w0 = (1 - θ) * P.w0 + θ * P.w0 := by
    change P.w0 = _
    ring
  have h := WeightedPlacedTensor.ex_convex F P P.y y' P.wt w' P.w0 P.w0 hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end AbcFoundations.Tiling.PatternTensors
