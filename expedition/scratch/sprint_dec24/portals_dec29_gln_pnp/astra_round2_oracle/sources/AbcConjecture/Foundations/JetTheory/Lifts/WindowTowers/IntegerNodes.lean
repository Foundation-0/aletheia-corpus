module

public import AbcConjecture.Foundations.JetTheory.Lifts.Tower
public import AbcConjecture.Foundations.JetTheory.WindowJets
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowTowerLifts
open HCone ShiftOrder
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n : ℕ}

def PShift (x y : UniformVariablePoint W n) : Prop :=
  ∀ L L', Unif (pair L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem uniform_pair_linearForm {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂)) (s : ℤ) : Unif (pair (ln E₁ E₂ s) E₂) := by
  obtain ⟨u₁, u₂, ind⟩ := unif_pair_iff.1 hE
  obtain ⟨v, ind'⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact unif_pair_iff.2 ⟨v, u₂, ind'⟩

variable {x y z : UniformVariablePoint W n}
theorem PShift.smul (h : PShift x y) (c : ℝ≥0) : PShift (UniformVariablePoint.mul c x) (UniformVariablePoint.mul c y) := fun L L' hL => by
  rw [← smul_box, ← smul_box, h L L' hL]

theorem PShift.label_linearForm_congr (h : PShift x y) {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (ln E₁ E₂ s) ⊞₂ y E₂ = x (ln E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (ln E₁ E₂ (t + p)) ⊞₂ y E₂ = x (ln E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (uniform_pair_linearForm hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [ln]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev node (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem PShift.label_node (h : PShift x y) {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂)) (s : ℤ) :
    lab x y E₁ E₂ (node p s) = x (ln E₁ E₂ s) ⊞₂ y E₂ := by
  have line : planeLine E₁ E₂ (node p s) = ln E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [ln, planeLine, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.label_linearForm_congr hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem PShift.trans [W.IsDense] (h : PShift x y) (hx : Eqv x) (hy : IsNormalPoint y) (hz : Eqv z) (h' : ShiftLe y z) :
    PShift x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := unif_pair_iff.1 hL
  have fz := fun A : NameSampleSpace → ZMod (p ^ n) => (hz.fix u').mono (funOf_snd A L')
  have move₁ : ∀ {A D}, Free A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.inN D t.unifD
    have fy := hy.eqv.fix t.unifD
    rw [(N_cancel_var t.indep_pair_shear n fy ((hx.fix t.unifA).mono (funOf_fst A L')) (fz A)).2,
      (N_cancel_var t'.indep_pair_shear n fy ((hx.fix t'.unifA).mono (funOf_fst _ L')) (fz _)).2, box_comm (y D),
      box_comm (y D), h A D t.unif]
  have move₂ : ∀ {A D}, Free A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.fix t.unifA).mono (funOf_fst A L')
    rw [box_comm (x A), (N_cancel_var t.indep_pair_shear (hy.inN D t.unifD) (hy.eqv.fix t.unifD) (fz A) fx).2,
      (N_cancel_var t'.indep_pair_shear (hy.inN _ t'.unifD) (hy.eqv.fix t'.unifD) (fz A) fx).2,
      h' D L' (unif_pair_iff.2 ⟨t.unifD, u', t.indD⟩)]
  obtain ⟨D, t⟩ := exists_free u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← move₁ t₁, ← move₂ (t₁.left fun c => p * c.1), sum, move₁ (t.right fun c => c), move₂ t]
  have f₁ : Fix (pair L L') (x fun ω => L ω + p * L' ω) :=
    (hx.fix t₁.unifA).mono (funOf_comp (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (pair L L'))
  rw [← dist_eq_zero, ← (N_cancel_var t.indep_pair_shear (hy.inN D t.unifD) (hy.eqv.fix t.unifD)
    ((cone_fix _).1.box _ f₁ _ (fz L)) ((cone_fix _).1.box _ ((hx.fix u).mono (funOf_fst L L')) _ (fz L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def nodes (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => node p (c i)

theorem node_injective (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => node p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem card_nodes (hc : Function.Injective fun i => (c i : ZMod p)) : (nodes p c).card = k := by
  classical
  rw [nodes, Finset.card_image_of_injective _ (node_injective hc), Finset.card_univ, Fintype.card_fin]

theorem rat_node (s : ℤ) : rat (K := Kb p) p (node p s) = ((s : Kb p) : OnePoint (Kb p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (Kb p)) s)

theorem integerNodeFiber_eq_rationalNodeFiber {M : FiniteLengthSystem.{0} (Kb p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (node p (c i)) = z i) (s : ℤ) : hZ p c z s = hR p (nodes p c) w (node p s) := by
  classical
  have image : (nodes p c).map (rat (K := Kb p) p) =
      Finset.univ.image fun i => ((c i : Kb p) : OnePoint (Kb p)) := by
    ext v
    simp [nodes, rat_node]
  rw [hZ, hR, rat_node]
  refine (hInf_congr p _ _ _ _ fun v hv => ?_).trans (congrArg (hInf p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : Kb p) : OnePoint (Kb p)) = v := by simpa using hv
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← rat_node, Function.leftInverse_invFun (rat p).injective]

theorem threeNodes_injective_zmod (hp : 7 ≤ p) : Function.Injective fun v => (((n3 v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, n3 v < p := fun v => by fin_cases v <;> simp [n3] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [n3]

theorem nodes_eq_nodesZeroTwoThree : nodes p (fun v => (n3 v : ℤ)) = NodesZeroTwoThree p := by
  ext v
  simp [nodes, NodesZeroTwoThree, n3, Fin.exists_fin_succ, node]

end AbcFoundations.JetTheory.WindowTowerLifts
