module

public import AbcConjecture.Foundations.Tiling.Pencil
public import AbcConjecture.Foundations.Tiling.PencilLaws.StageLaws
public import AbcConjecture.Foundations.Tiling.WeightedTensors.Products

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.CokernelSymbol
open Flat (V1)

variable (F : Flat) {A : Type} [Fintype A]

theorem img_of_pull {a b : WeightedPlacedTensor} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.tot x ≤ b.tot (ψ x)) : a.Img b := by
  refine (WeightedPlacedTensor.step_of_ker (K := fun x x' => chi (x' = ψ x)) (indicator_mem_localKernelSubmonoid b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).img
  · rw [sum_chi_mul, hT]
  · obtain rfl : x' = ψ x := chi_ne_zero.1 h'
    exact hw x (hT x ▸ h)

theorem rawValue_move_le (a : WeightedPlacedTensor) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → E2) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.at_ y a.wt a.w0).rv F ≤ a.rv F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := weightedValue_update_le F.toPFun h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.eucl, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (toIntegralFunctional F.toPFun y).letterWeightedValue a.T a.wt + a.w0 ≤ (toIntegralFunctional F.toPFun a.y).letterWeightedValue a.T a.wt + a.w0 + _
  linarith

private theorem rawValue_le_of_exp_le {a b : WeightedPlacedTensor} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.rv F ≤ b.rv F + s := by
  rw [WeightedPlacedTensor.ex_of_ne_zero F 1 ha, WeightedPlacedTensor.ex_of_ne_zero F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem rawValue_told_le_add_pi_mul {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedPlacedTensor) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → E2) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.addLabelLegs v₀ c q).rv F ≤ a.rv F + Real.pi * R * Real.log (Fintype.card M) :=
  rawValue_le_of_exp_le F ((WeightedPlacedTensor.img_labelTransfer a v₀ c q).ne_zero h0) h0 (WeightedPlacedTensor.ex_labelTransfer_le_mul_exp_radius F a v₀ c q hR hq one_pos)

theorem rv_jointly_convex (a : WeightedPlacedTensor) (h0 : a.T ≠ 0) (y y' : a.V → E2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.at_ (s • y + t • y') (s • w + t • w') (s * c + t * c')).rv F ≤
      s * (a.at_ y w c).rv F + t * (a.at_ y' w' c').rv F := by
  have h := (convexOn_weightedValue_places_weights F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (toIntegralFunctional F.toPFun (s • y + t • y')).letterWeightedValue a.T (s • w + t • w') ≤
    s * (toIntegralFunctional F.toPFun y).letterWeightedValue a.T w + t * (toIntegralFunctional F.toPFun y').letterWeightedValue a.T w' at h
  change (toIntegralFunctional F.toPFun (s • y + t • y')).letterWeightedValue a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((toIntegralFunctional F.toPFun y).letterWeightedValue a.T w + c) + t * ((toIntegralFunctional F.toPFun y').letterWeightedValue a.T w' + c')
  linarith

theorem at_congr (a : WeightedPlacedTensor) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.at_ y w c = a.at_ y' w' c' := by rw [hy, hw, hc]

theorem axis_add (s t : ℝ) : (!₂[0, s] : E2) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem axis_smul (s t : ℝ) : s • (!₂[0, t] : E2) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem axis_zero : (!₂[0, 0] : E2) = 0 := by
  ext i
  fin_cases i <;> simp

theorem norm_axis {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : E2)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def raw (s : ℝ) (t u : End A) : WeightedPlacedTensor := link s t u fun β α => chi (β = α)

theorem rawValue_pair_add_eq_raw (s : ℝ) (t u : End A) :
    (pair s t u).rv F + s * Real.log (Fintype.card A) = (raw s t u).rv F :=
  (congrArg (· + _) (WeightedPlacedTensor.value_up_eq_add F (raw s t u) _)).trans (neg_add_cancel_right ..)

theorem raw_tensor_apply (s : ℝ) (t u : End A) (z) :
    (raw s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_chi_mul' β _)

theorem plain_T (ω : A) (z) : (End.plain A).T ω z = chi (z () = ω) := (ite_eq_chi_mul 1).trans (mul_one _)

theorem plain_tot (z) : (End.plain A).tot z = 0 := (add_zero _).trans sum_const_zero

theorem plain_ne [Nonempty A] : ∃ ω, (End.plain A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (plain_T ..).trans_ne (chi_ne_zero.2 rfl)⟩⟩

def plainTargetLettersWire (s : ℝ) (u : End A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (raw s (End.plain A) u).X v := Sum.rec (fun _ => ω) x

theorem raw_plain_tensor_wire (s : ℝ) (u : End A) (ω x) : (raw s (End.plain A) u).T (plainTargetLettersWire s u ω x) = u.T ω x :=
  (raw_tensor_apply ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (plain_T ..)).trans (sum_chi_mul' _ _))

theorem raw_plain_tot_wire (s : ℝ) (u : End A) (ω x) : (raw s (End.plain A) u).tot (plainTargetLettersWire s u ω x) = u.tot x :=
  (tot_link ..).trans ((congrArg (· + _) (plain_tot _)).trans (zero_add _))

theorem raw_plain_tensor_ne_zero (s : ℝ) {u : End A} (hu : ∃ ω, u.T ω ≠ 0) : (raw s (End.plain A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨plainTargetLettersWire s u ω x, (raw_plain_tensor_wire ..).trans_ne hx⟩

section wires
variable (s : ℝ) (u : End A) (m : ℕ)

def parallelPlainWires : WeightedPlacedTensor := WeightedValue.pi fun _ : Fin m => raw s (End.plain A) u

variable {m} in
def wireLettersAt (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (parallelPlainWires s u m).X v :=
  fun p => plainTargetLettersWire s u (ω p.1) (x p.1) p.2

theorem wires_tensor_eq_prod (ω x) : (parallelPlainWires s u m).T (wireLettersAt s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (raw s (End.plain A) u).T (plainTargetLettersWire s u (ω p) (x p))) _ fun p => raw_plain_tensor_wire s u (ω p) (x p)

theorem wires_tot_eq_sum (ω x) : (parallelPlainWires s u m).tot (wireLettersAt s u ω x) = ∑ p, u.tot (x p) :=
  (WeightedValue.tot_pi ..).trans (sum_congr rfl fun p _ => raw_plain_tot_wire s u (ω p) (x p))

variable {u}
theorem wires_tensor_ne_zero (hu : ∃ ω, u.T ω ≠ 0) : (parallelPlainWires s u m).T ≠ 0 := WeightedValue.pi_ne_zero fun _ => raw_plain_tensor_ne_zero s hu

theorem rawValue_wires (hu : ∃ ω, u.T ω ≠ 0) : (parallelPlainWires s u m).rv F = m * (raw s (End.plain A) u).rv F := by
  rw [parallelPlainWires, WeightedValue.value_pi_eq_sum F _ fun _ => raw_plain_tensor_ne_zero s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end wires

theorem rawValue_raw_plain [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (raw s (End.plain A) (End.plain A)).rv F = s * Real.log (Fintype.card A) := by
  have h := ex_pair_plain (A := A) F hs 1
  rw [WeightedPlacedTensor.ex_of_ne_zero F 1 (a := pair s _ _) (raw_plain_tensor_ne_zero s plain_ne), div_one, Real.exp_eq_one_iff] at h
  rw [← rawValue_pair_add_eq_raw, h, zero_add]

end AbcFoundations.Tiling.CokernelSymbol
